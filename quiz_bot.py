"""
Telegram Quiz Bot — 2-versiya.

Nimalar qila oladi:
  • Admin yuborgan .txt testni bazaga saqlaydi va xohlasa guruhga vaqtli quiz qilib tashlaydi.
  • Ruxsati bor foydalanuvchilar shaxsiy xabarda testlarni mustaqil yechadi.
  • Umumiy va haftalik reyting, shaxsiy natijalar, xatolar ustida ishlash.
  • Shaxsiy test va dueldagi har bir savol ostida "Savolda xato bor" tugmasi — shikoyat adminga keladi.
  • 1vs1 duel: havola orqali do'stni chaqirish yoki online raqib qidirish, alohida duel reytingi.
  • Dostup cheklangan: GROUP_ID dagi guruhlar a'zolari yoki admin tasdiqlagan odamlar kiradi.

O'rnatish:
    pip install aiogram==3.*
Ishga tushirish (Windows, start.bat ichida):
    set BOT_TOKEN=123456:ABC...
    set GROUP_ID=-1001111111111,-1002222222222   <- bir nechta guruh vergul bilan
    set ADMIN_ID=123456789
    python quiz_bot.py

Baza: DATABASE_URL berilsa PostgreSQL (Neon/Supabase) ishlatiladi, aks holda lokal quiz.db (SQLite).

Test formati (savollar orasida bitta bo'sh qator, to'g'ri javob oldida *):

    1. O'zbekiston poytaxti qaysi shahar?
    A) Samarqand
    *B) Toshkent
    C) Buxoro
    D) Xiva
    Izoh: 1930-yildan beri poytaxt Toshkent.
"""

import asyncio
import json
import logging
import os
import random
import re
import secrets
import sqlite3
import tempfile
import threading
import time
from datetime import datetime
from functools import partial
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import quote

from aiogram import Bot, Dispatcher, F
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.types import (
    CallbackQuery,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    PollAnswer,
    User,
)

BOT_TOKEN = os.environ["BOT_TOKEN"]
# Kodga yozilgan guruhlar — start.bat dagi GROUP_ID ga qo'shimcha ravishda ishlatiladi
EXTRA_GROUP_IDS = [
    -1004357418763,
    -1003932125038,
    -1004329895291,
]
_env_ids = [int(x) for x in os.environ.get("GROUP_ID", "").split(",") if x.strip()]
# Takrorlanganlarni olib tashlaymiz, tartib saqlanadi
GROUP_IDS = list(dict.fromkeys(_env_ids + EXTRA_GROUP_IDS))
ADMIN_ID = int(os.environ["ADMIN_ID"])
DB_PATH = os.environ.get("DB_PATH") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "quiz.db")
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()

# Guruhda har bir savol shuncha soniya ochiq turadi (Telegram: 5–600)
QUESTION_SECONDS = 23
# Guruhda test boshlanishidan oldin teskari sanoq (soniya)
COUNTDOWN_SECONDS = 10
# Guruhda savol yopilgandan keyin keyingisigacha qo'shimcha pauza
GAP_SECONDS = 2
# Shaxsiy testda har bir savolga vaqt va javobdan keyingi pauza
PRIVATE_SECONDS = 25
PRIVATE_GAP = 2
# Shaxsiy testda ketma-ket shuncha savol javobsiz qolsa, test to'xtatiladi
PRIVATE_MAX_MISSED = 3
# "Xatolarim" rejimida bir martada beriladigan savollar soni
MISTAKES_BATCH = 20
# Duel: savollar soni, har savolga vaqt, savollar orasidagi pauza
DUEL_QUESTIONS = 10
DUEL_SECONDS = 20
DUEL_GAP = 2
# Duel oldidan ikkala o'yinchi "Tayyorman" ni bosishi uchun vaqt va undan keyingi teskari sanoq
DUEL_READY_SECONDS = 30
DUEL_COUNTDOWN = 5
# Online raqib shuncha soniya qidiriladi
DUEL_SEARCH_SECONDS = 120
# Duel reytingi (Elo): boshlang'ich ball va bitta duelda o'zgarish kuchi
ELO_START = 1000
ELO_K = 32
# Ro'yxatlar
TESTS_PER_PAGE = 8
RATING_TOP = 20

# Telegram cheklovlari
MAX_QUESTION = 300
MAX_OPTION = 100
MAX_EXPLANATION = 200
MIN_OPTIONS, MAX_OPTIONS = 2, 10
MAX_MESSAGE = 4096

OPTION_RE = re.compile(r"^\s*(\*?)\s*([A-Ja-j])[\)\.]\s*(.+)$")
EXPLANATION_RE = re.compile(r"^\s*izoh\s*:\s*(.+)$", re.IGNORECASE)
NUMBER_PREFIX_RE = re.compile(r"^\s*\d+\s*[\.\)]\s*")

MEDALS = ["🥇", "🥈", "🥉"]
MEMBER_STATUSES = {"creator", "administrator", "member"}

bot = Bot(BOT_TOKEN)
dp = Dispatcher()

# Bir vaqtda faqat bitta guruh testi yuboriladi
sending = asyncio.Lock()
# Ochiq quizlar: {poll_id: {"kind": "group" | "private", ...}}
active_polls: dict[str, dict] = {}
# Shaxsiy test yechayotganlar: {user_id: {"stop", "event", "poll_id", "task"}}
sessions: dict[int, dict] = {}
# Duel havolalari: {kod: {"host": user_id, "test_id": 0 yoki test ID, "topic": mavzu nomi}}
invites: dict[str, dict] = {}
# Online raqib kutayotgan odam (bir vaqtda bitta): user_id va vaqt tugashini kutuvchi vazifa
queue: dict = {"user_id": None, "task": None}
# Fon vazifalari (o'chib ketmasligi uchun havolasi saqlanadi)
background: set = set()
# Bot username (ishga tushganda to'ldiriladi) — duel havolasi uchun
bot_info: dict = {"username": ""}
# Guruh nomlari (ishga tushganda to'ldiriladi): {group_id: title}
group_titles: dict[int, str] = {}
# Bot admin bo'lgan guruhlar (ishga tushganda to'ldiriladi) — faqat shularning a'zolari botga avtomatik kiradi
access_group_ids: list[int] = []

FORMAT_HELP = (
    "Testlarni shu formatda yuboring (matn yoki .txt fayl):\n\n"
    "1. Savol matni?\n"
    "A) variant\n"
    "*B) to'g'ri variant\n"
    "C) variant\n"
    "Izoh: ixtiyoriy tushuntirish\n\n"
    "2. Keyingi savol...\n\n"
    "• Savollar orasida bitta bo'sh qator\n"
    "• To'g'ri javob oldiga * qo'ying\n"
    f"• Variantlar soni {MIN_OPTIONS}–{MAX_OPTIONS}\n"
    "• Test nomi fayl nomidan olinadi"
)

ADMIN_HELP = (
    "👑 Admin buyruqlari:\n"
    "/id — shu chatning ID si (guruhda ham ishlaydi)\n"
    "/azolar — ruxsatlar ro'yxati\n"
    "/qosh 123456 — odamga ruxsat berish\n"
    "/chiqar 123456 — odamni bloklash\n"
    "/nom 5 Yangi nom — testni qayta nomlash (5 — test ID si)\n"
    "/baza — baza faylining nusxasi\n\n"
    "Test qo'shish uchun .txt fayl yuboring.\n\n" + FORMAT_HELP
)

# ───────────────────────── Baza ─────────────────────────

SCHEMA_SQLITE = f"""
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY,
    name TEXT NOT NULL,
    username TEXT,
    status TEXT NOT NULL DEFAULT 'new',
    joined INTEGER NOT NULL,
    duel_rating REAL NOT NULL DEFAULT {ELO_START},
    duel_wins INTEGER NOT NULL DEFAULT 0,
    duel_losses INTEGER NOT NULL DEFAULT 0,
    duel_draws INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS tests (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    title TEXT NOT NULL,
    active INTEGER NOT NULL DEFAULT 1,
    created INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS questions (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    test_id INTEGER NOT NULL,
    question TEXT NOT NULL,
    options TEXT NOT NULL,
    correct INTEGER NOT NULL,
    explanation TEXT
);
CREATE TABLE IF NOT EXISTS answers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    question_id INTEGER NOT NULL,
    correct INTEGER NOT NULL,
    at INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS answers_user_question ON answers (user_id, question_id);
CREATE TABLE IF NOT EXISTS results (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    title TEXT NOT NULL,
    correct INTEGER NOT NULL,
    total INTEGER NOT NULL,
    at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS reports (
    user_id INTEGER NOT NULL,
    question_id INTEGER NOT NULL,
    at INTEGER NOT NULL,
    PRIMARY KEY (user_id, question_id)
);
CREATE TABLE IF NOT EXISTS duels (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    a_id INTEGER NOT NULL,
    b_id INTEGER NOT NULL,
    a_score INTEGER NOT NULL,
    b_score INTEGER NOT NULL,
    winner_id INTEGER,
    at INTEGER NOT NULL
);
"""

SCHEMA_PG = f"""
CREATE TABLE IF NOT EXISTS users (
    id BIGINT PRIMARY KEY,
    name TEXT NOT NULL,
    username TEXT,
    status TEXT NOT NULL DEFAULT 'new',
    joined BIGINT NOT NULL,
    duel_rating DOUBLE PRECISION NOT NULL DEFAULT {ELO_START},
    duel_wins INTEGER NOT NULL DEFAULT 0,
    duel_losses INTEGER NOT NULL DEFAULT 0,
    duel_draws INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS tests (
    id SERIAL PRIMARY KEY,
    title TEXT NOT NULL,
    active INTEGER NOT NULL DEFAULT 1,
    created BIGINT NOT NULL
);
CREATE TABLE IF NOT EXISTS questions (
    id SERIAL PRIMARY KEY,
    test_id INTEGER NOT NULL,
    question TEXT NOT NULL,
    options TEXT NOT NULL,
    correct INTEGER NOT NULL,
    explanation TEXT
);
CREATE TABLE IF NOT EXISTS answers (
    id SERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    question_id INTEGER NOT NULL,
    correct INTEGER NOT NULL,
    at BIGINT NOT NULL
);
CREATE INDEX IF NOT EXISTS answers_user_question ON answers (user_id, question_id);
CREATE TABLE IF NOT EXISTS results (
    id SERIAL PRIMARY KEY,
    user_id BIGINT NOT NULL,
    title TEXT NOT NULL,
    correct INTEGER NOT NULL,
    total INTEGER NOT NULL,
    at BIGINT NOT NULL
);
CREATE TABLE IF NOT EXISTS reports (
    user_id BIGINT NOT NULL,
    question_id INTEGER NOT NULL,
    at BIGINT NOT NULL,
    PRIMARY KEY (user_id, question_id)
);
CREATE TABLE IF NOT EXISTS duels (
    id SERIAL PRIMARY KEY,
    a_id BIGINT NOT NULL,
    b_id BIGINT NOT NULL,
    a_score INTEGER NOT NULL,
    b_score INTEGER NOT NULL,
    winner_id BIGINT,
    at BIGINT NOT NULL
);
"""


class Database:
    """SQLite va PostgreSQL uchun yagona interfeys."""

    def __init__(self, url: str, sqlite_path: str):
        self.url = url
        self.sqlite_path = sqlite_path
        self.is_pg = bool(url)
        self._tx = None
        self.conn = self._connect()
        self._init_schema()

    def _connect(self):
        if self.is_pg:
            import psycopg
            from psycopg.rows import dict_row

            return psycopg.connect(
                self.url,
                autocommit=True,
                row_factory=dict_row,
                keepalives=1,
                keepalives_idle=30,
                keepalives_interval=10,
                keepalives_count=5,
            )
        conn = sqlite3.connect(self.sqlite_path)
        conn.row_factory = sqlite3.Row
        return conn

    def _init_schema(self):
        if self.is_pg:
            for stmt in SCHEMA_PG.strip().split(";"):
                if stmt.strip():
                    self.conn.execute(stmt)
            return
        self.conn.executescript(SCHEMA_SQLITE)
        cols = {r["name"] for r in self.conn.execute("PRAGMA table_info(users)")}
        for name, ddl in (
            ("duel_rating", f"REAL NOT NULL DEFAULT {ELO_START}"),
            ("duel_wins", "INTEGER NOT NULL DEFAULT 0"),
            ("duel_losses", "INTEGER NOT NULL DEFAULT 0"),
            ("duel_draws", "INTEGER NOT NULL DEFAULT 0"),
        ):
            if name not in cols:
                self.conn.execute(f"ALTER TABLE users ADD COLUMN {name} {ddl}")
        self.conn.commit()

    def _ensure_open(self):
        if self.is_pg and self.conn.closed:
            self.conn = self._connect()

    def _sql(self, query: str) -> str:
        return query.replace("?", "%s") if self.is_pg else query

    def execute(self, query: str, params=()):
        self._ensure_open()
        return self.conn.execute(self._sql(query), params)

    def executemany(self, query: str, seq):
        self._ensure_open()
        sql = self._sql(query)
        if self.is_pg:
            with self.conn.cursor() as cur:
                cur.executemany(sql, seq)
            return
        self.conn.executemany(sql, seq)

    def __enter__(self):
        self._ensure_open()
        if self.is_pg:
            self._tx = self.conn.transaction()
            self._tx.__enter__()
        else:
            self.conn.__enter__()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        if self.is_pg:
            tx, self._tx = self._tx, None
            return tx.__exit__(exc_type, exc_val, exc_tb)
        return self.conn.__exit__(exc_type, exc_val, exc_tb)


db = Database(DATABASE_URL, DB_PATH)


def upsert_user(user: User):
    """Foydalanuvchini bazaga yozadi yoki ismini yangilaydi. Ruxsat holatiga tegmaydi."""
    with db:
        db.execute(
            "INSERT INTO users (id, name, username, joined) VALUES (?, ?, ?, ?) "
            "ON CONFLICT(id) DO UPDATE SET name = excluded.name, username = excluded.username",
            (user.id, user.full_name, user.username, int(time.time())),
        )


def user_status(user_id: int) -> str:
    row = db.execute("SELECT status FROM users WHERE id = ?", (user_id,)).fetchone()
    return row["status"] if row else "new"


def set_status(user_id: int, status: str):
    with db:
        db.execute(
            "INSERT INTO users (id, name, status, joined) VALUES (?, ?, ?, ?) "
            "ON CONFLICT(id) DO UPDATE SET status = excluded.status",
            (user_id, str(user_id), status, int(time.time())),
        )


def save_test(title: str, quizzes: list) -> tuple[int, bool]:
    """Testni saqlaydi. Shu nomli eski test bo'lsa, u arxivlanadi. (test_id, almashtirildimi) qaytaradi."""
    with db:
        replaced = db.execute("UPDATE tests SET active = 0 WHERE title = ? AND active = 1", (title,)).rowcount > 0
        test_id = db.execute(
            "INSERT INTO tests (title, created) VALUES (?, ?) RETURNING id", (title, int(time.time()))
        ).fetchone()["id"]
        db.executemany(
            "INSERT INTO questions (test_id, question, options, correct, explanation) VALUES (?, ?, ?, ?, ?)",
            [
                (test_id, q["question"], json.dumps(q["options"], ensure_ascii=False), q["correct"], q["explanation"])
                for q in quizzes
            ],
        )
    return test_id, replaced


def question_from_row(row) -> dict:
    return {
        "id": row["id"],
        "question": row["question"],
        "options": json.loads(row["options"]),
        "correct": row["correct"],
        "explanation": row["explanation"],
    }


def load_questions(test_id: int) -> list:
    rows = db.execute("SELECT * FROM questions WHERE test_id = ? ORDER BY id", (test_id,)).fetchall()
    return [question_from_row(r) for r in rows]


def get_test(test_id: int):
    """Faol testni qaytaradi (id, title, n) yoki None."""
    return db.execute(
        "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t JOIN questions q ON q.test_id = t.id "
        "WHERE t.id = ? AND t.active = 1 GROUP BY t.id, t.title",
        (test_id,),
    ).fetchone()


def list_tests() -> list:
    return db.execute(
        "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t JOIN questions q ON q.test_id = t.id "
        "WHERE t.active = 1 GROUP BY t.id, t.title ORDER BY t.title"
    ).fetchall()


def record_answer(user_id: int, question_id: int, correct: bool):
    with db:
        db.execute(
            "INSERT INTO answers (user_id, question_id, correct, at) VALUES (?, ?, ?, ?)",
            (user_id, question_id, int(correct), int(time.time())),
        )


def mistakes(user_id: int) -> list:
    """Oxirgi urinishda noto'g'ri yechilgan (yoki javobsiz qolgan) savollar."""
    rows = db.execute(
        "SELECT q.* FROM answers a "
        "JOIN questions q ON q.id = a.question_id "
        "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
        "WHERE a.correct = 0 AND a.id IN "
        "(SELECT MAX(id) FROM answers WHERE user_id = ? GROUP BY question_id)",
        (user_id,),
    ).fetchall()
    return [question_from_row(r) for r in rows]


def duel_questions(test_id: int) -> list:
    """Duel uchun tasodifiy savollar: test_id = 0 bo'lsa barcha faol testlardan aralash."""
    if test_id:
        rows = db.execute(
            "SELECT * FROM questions WHERE test_id = ? ORDER BY RANDOM() LIMIT ?", (test_id, DUEL_QUESTIONS)
        ).fetchall()
    else:
        rows = db.execute(
            "SELECT q.* FROM questions q JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            "ORDER BY RANDOM() LIMIT ?",
            (DUEL_QUESTIONS,),
        ).fetchall()
    return [question_from_row(r) for r in rows]


def duel_profile(user_id: int):
    return db.execute(
        "SELECT name, duel_rating, duel_wins, duel_losses, duel_draws FROM users WHERE id = ?", (user_id,)
    ).fetchone()


def finish_duel(a: int, b: int, a_score: int, b_score: int, winner) -> dict:
    """Duel natijasini yozadi va Elo reytingini yangilaydi. {user_id: (eski, yangi)} qaytaradi."""
    ra, rb = duel_profile(a)["duel_rating"], duel_profile(b)["duel_rating"]
    expected_a = 1 / (1 + 10 ** ((rb - ra) / 400))
    actual_a = 0.5 if winner is None else float(winner == a)
    new_a = ra + ELO_K * (actual_a - expected_a)
    new_b = rb + ELO_K * ((1 - actual_a) - (1 - expected_a))
    column = {a: "duel_draws", b: "duel_draws"}
    if winner is not None:
        loser = b if winner == a else a
        column = {winner: "duel_wins", loser: "duel_losses"}
    with db:
        for uid, new in ((a, new_a), (b, new_b)):
            db.execute(f"UPDATE users SET duel_rating = ?, {column[uid]} = {column[uid]} + 1 WHERE id = ?", (new, uid))
        db.execute(
            "INSERT INTO duels (a_id, b_id, a_score, b_score, winner_id, at) VALUES (?, ?, ?, ?, ?, ?)",
            (a, b, a_score, b_score, winner, int(time.time())),
        )
    return {a: (ra, new_a), b: (rb, new_b)}


def rating_rows(since: int) -> list:
    """Reyting: har bir savolga faqat birinchi urinish hisoblanadi."""
    return db.execute(
        "SELECT u.id, u.name, SUM(a.correct) AS pts, COUNT(*) AS tried "
        "FROM answers a JOIN users u ON u.id = a.user_id "
        "WHERE a.at >= ? AND a.id IN (SELECT MIN(id) FROM answers GROUP BY user_id, question_id) "
        "GROUP BY u.id, u.name HAVING SUM(a.correct) > 0 ORDER BY pts DESC, tried ASC, u.name",
        (since,),
    ).fetchall()


# ───────────────────────── Matn va tugmalar ─────────────────────────


def kb(rows: list) -> InlineKeyboardMarkup:
    """[[(matn, callback), ...], ...] ro'yxatidan inline klaviatura yasaydi."""
    return InlineKeyboardMarkup(
        inline_keyboard=[[InlineKeyboardButton(text=t, callback_data=d) for t, d in row] for row in rows]
    )


MENU_TEXT = "Bo'limni tanlang:"
MENU = kb([
    [("📚 Testlar", "tl:0")],
    [("⚔️ Duel", "d")],
    [("🔁 Xatolarim", "err")],
    [("🏆 Reyting", "r:a"), ("📊 Natijalarim", "me")],
])
BACK_TO_MENU = [("⬅️ Menyu", "m")]


def parse_quizzes(text: str):
    """Matnni quizlar ro'yxatiga aylantiradi. (quizzes, errors) qaytaradi."""
    blocks = [b.strip() for b in re.split(r"\n\s*\n", text.strip()) if b.strip()]
    quizzes, errors = [], []

    for n, block in enumerate(blocks, start=1):
        question_lines, options, correct, explanation = [], [], None, None

        for line in block.splitlines():
            exp = EXPLANATION_RE.match(line)
            opt = OPTION_RE.match(line)
            if exp:
                explanation = exp.group(1).strip()
            elif opt:
                if opt.group(1):
                    if correct is not None:
                        errors.append(f"{n}-savol: bir nechta to'g'ri javob belgilangan")
                    correct = len(options)
                options.append(opt.group(3).strip())
            elif not options:
                question_lines.append(line.strip())

        question = NUMBER_PREFIX_RE.sub("", " ".join(question_lines)).strip()

        if not question:
            errors.append(f"{n}-savol: savol matni yo'q")
        elif len(question) > MAX_QUESTION:
            errors.append(f"{n}-savol: savol {len(question)} belgi (maks {MAX_QUESTION})")
        if not MIN_OPTIONS <= len(options) <= MAX_OPTIONS:
            errors.append(f"{n}-savol: {len(options)} ta variant ({MIN_OPTIONS}–{MAX_OPTIONS} bo'lishi kerak)")
        for i, o in enumerate(options):
            if len(o) > MAX_OPTION:
                errors.append(f"{n}-savol, {chr(65 + i)} variant: {len(o)} belgi (maks {MAX_OPTION})")
        if correct is None:
            errors.append(f"{n}-savol: to'g'ri javob (*) belgilanmagan")
        if explanation and len(explanation) > MAX_EXPLANATION:
            errors.append(f"{n}-savol: izoh {len(explanation)} belgi (maks {MAX_EXPLANATION})")

        quizzes.append({
            "question": question,
            "options": options,
            "correct": correct,
            "explanation": explanation,
        })

    return quizzes, errors


def title_from_filename(file_name: str) -> str:
    """'mahalliy_hokimiyat_test.txt' -> 'Mahalliy hokimiyat'."""
    name = re.sub(r"\.txt$", "", file_name, flags=re.IGNORECASE)
    name = re.sub(r"[_\s]*test$", "", name, flags=re.IGNORECASE)
    name = name.replace("_", " ").strip()[:60]
    return name[:1].upper() + name[1:] if name else "Test"


def split_message(text: str) -> list[str]:
    """Telegram xabari 4096 belgidan oshmasligi uchun qatorlar bo'yicha bo'ladi."""
    parts, cur = [], ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > MAX_MESSAGE:
            parts.append(cur)
            cur = ""
        cur += line + "\n"
    parts.append(cur)
    return parts


def countdown_text(total: int, left: int) -> str:
    head = (
        f"📢 DIQQAT! Test boshlanmoqda!\n\n"
        f"📋 Savollar soni: {total} ta\n"
        f"⏱ Har bir savolga: {QUESTION_SECONDS} soniya\n\n"
    )
    if left > 0:
        return head + f"⏳ Boshlanishiga: {left}"
    return head + "🚀 BOSHLADIK!"


def leaderboard(scores: dict, total: int) -> str:
    """Bitta guruh testining natijalari."""
    if not scores:
        return f"🏁 Test tugadi ({total} ta savol).\nHech kim javob bermadi."

    ranked = sorted(scores.values(), key=lambda s: (-s["correct"], -s["answered"], s["name"]))
    lines = [f"🏆 NATIJALAR — {total} ta savol\n"]
    place, prev = 0, None
    for i, s in enumerate(ranked):
        if s["correct"] != prev:
            place, prev = i + 1, s["correct"]
        mark = MEDALS[place - 1] if place <= 3 else f"{place}."
        lines.append(f"{mark} {s['name']} — {s['correct']}/{total}")
    lines.append(f"\n👥 Ishtirokchilar: {len(ranked)}")
    return "\n".join(lines)


def rating_text(rows: list, title: str, me_id: int) -> str:
    """Umumiy/haftalik reyting matni. Teng ballga bir xil o'rin beriladi."""
    lines = [f"🏆 {title}", "Ball: har bir savolga birinchi urinishdagi to'g'ri javob.\n"]
    if not rows:
        return "\n".join(lines) + "Hozircha natija yo'q."

    place, prev, mine = 0, None, None
    for i, r in enumerate(rows):
        if r["pts"] != prev:
            place, prev = i + 1, r["pts"]
        if r["id"] == me_id:
            mine = (place, r["pts"])
        if i < RATING_TOP:
            mark = MEDALS[place - 1] if place <= 3 else f"{place}."
            lines.append(f"{mark} {r['name']} — {r['pts']}")

    lines.append(f"\n👥 Jami: {len(rows)}")
    if mine:
        lines.append(f"📍 Sizning o'rningiz: {mine[0]} ({mine[1]} ball)")
    else:
        lines.append("📍 Siz hali reytingda yo'qsiz.")
    return "\n".join(lines)


def stats_text(user_id: int) -> str:
    per_test = db.execute(
        "SELECT t.title, SUM(a.correct) AS c, COUNT(*) AS n "
        "FROM answers a JOIN questions q ON q.id = a.question_id JOIN tests t ON t.id = q.test_id "
        "WHERE a.id IN (SELECT MIN(id) FROM answers WHERE user_id = ? GROUP BY question_id) "
        "GROUP BY t.title ORDER BY 1.0 * SUM(a.correct) / COUNT(*)",
        (user_id,),
    ).fetchall()
    if not per_test:
        return "📊 Natijalarim\n\nSiz hali test yechmagansiz."

    tried = sum(r["n"] for r in per_test)
    right = sum(r["c"] for r in per_test)
    lines = [
        "📊 Natijalarim (birinchi urinishlar bo'yicha)\n",
        f"Yechilgan savollar: {tried}",
        f"To'g'ri: {right} ({right * 100 // tried}%)",
        f"Tuzatilmagan xatolar: {len(mistakes(user_id))}",
        "\nMavzular (eng kuchsizidan boshlab):",
    ]
    lines += [f"• {r['title']} — {r['c']}/{r['n']} ({r['c'] * 100 // r['n']}%)" for r in per_test]

    last = db.execute(
        "SELECT title, correct, total, at FROM results WHERE user_id = ? ORDER BY id DESC LIMIT 5", (user_id,)
    ).fetchall()
    if last:
        lines.append("\nOxirgi testlar:")
        lines += [f"• {datetime.fromtimestamp(r['at']):%d.%m} {r['title']} — {r['correct']}/{r['total']}" for r in last]
    return "\n".join(lines)


def duel_menu(user_id: int) -> tuple[str, InlineKeyboardMarkup]:
    p = duel_profile(user_id)
    text = (
        "⚔️ Duel — 1vs1\n\n"
        f"{DUEL_QUESTIONS} ta savol, har biriga {DUEL_SECONDS} soniya. Ikkalangizga bir xil savol keladi.\n"
        "Duel ikkalangiz «Tayyorman» ni bosgandan keyingina boshlanadi.\n"
        "Ko'p to'g'ri topgan yutadi, teng bo'lsa tezroq javob bergan.\n\n"
        f"Reytingingiz: {round(p['duel_rating'])}\n"
        f"G'alaba {p['duel_wins']} · Mag'lubiyat {p['duel_losses']} · Durang {p['duel_draws']}"
    )
    markup = kb([
        [("🔗 Do'stni chaqirish", "dt:0")],
        [("🔎 Raqib qidirish", "ds")],
        [("🏆 Duel reytingi", "dr")],
        BACK_TO_MENU,
    ])
    return text, markup


def duel_topics_keyboard(page: int) -> InlineKeyboardMarkup:
    """Do'stni chaqirishda mavzu tanlash: aralash yoki bitta test."""
    tests = list_tests()
    pages = max(1, (len(tests) + TESTS_PER_PAGE - 1) // TESTS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    rows = [[("🎲 Aralash (barcha testlardan)", "dn:0")]]
    rows += [[(t["title"], f"dn:{t['id']}")] for t in tests[page * TESTS_PER_PAGE:(page + 1) * TESTS_PER_PAGE]]
    nav = []
    if page > 0:
        nav.append(("◀️", f"dt:{page - 1}"))
    if page < pages - 1:
        nav.append(("▶️", f"dt:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([("⬅️ Duel", "d")])
    return kb(rows)


def duel_rating_text(me_id: int) -> str:
    rows = db.execute(
        "SELECT id, name, duel_rating, duel_wins, duel_losses, duel_draws FROM users "
        "WHERE duel_wins + duel_losses + duel_draws > 0 ORDER BY duel_rating DESC, duel_wins DESC, name"
    ).fetchall()
    lines = ["🏆 Duel reytingi (1vs1)\n"]
    if not rows:
        return lines[0] + "Hozircha duel o'tkazilmagan."
    mine = None
    for i, r in enumerate(rows, start=1):
        if r["id"] == me_id:
            mine = (i, round(r["duel_rating"]))
        if i <= RATING_TOP:
            mark = MEDALS[i - 1] if i <= 3 else f"{i}."
            lines.append(
                f"{mark} {r['name']} — {round(r['duel_rating'])} "
                f"({r['duel_wins']}-{r['duel_losses']}-{r['duel_draws']})"
            )
    lines.append("\nQavs ichida: g'alaba-mag'lubiyat-durang")
    if mine:
        lines.append(f"📍 Sizning o'rningiz: {mine[0]} ({mine[1]} ball)")
    else:
        lines.append("📍 Siz hali duel o'tkazmagansiz.")
    return "\n".join(lines)


def tests_keyboard(page: int) -> InlineKeyboardMarkup:
    tests = list_tests()
    pages = max(1, (len(tests) + TESTS_PER_PAGE - 1) // TESTS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    chunk = tests[page * TESTS_PER_PAGE:(page + 1) * TESTS_PER_PAGE]
    rows = [[(f"{t['title']} ({t['n']})", f"t:{t['id']}")] for t in chunk]
    nav = []
    if page > 0:
        nav.append(("◀️", f"tl:{page - 1}"))
    if page < pages - 1:
        nav.append(("▶️", f"tl:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append(BACK_TO_MENU)
    return kb(rows)


def test_card(test, is_admin: bool) -> tuple[str, InlineKeyboardMarkup]:
    """Test sahifasi: nechta savol yechishni tanlash. Adminda guruhga tashlash va o'chirish ham bor."""
    text = f"📚 {test['title']}\n\nSavollar: {test['n']} ta\nHar bir savolga: {PRIVATE_SECONDS} soniya\n\nNechta savol yechasiz?"
    counts = [(str(n), f"go:{test['id']}:{n}") for n in (10, 20, 30) if n < test["n"]]
    rows = [counts] if counts else []
    rows.append([(f"Hammasi ({test['n']})", f"go:{test['id']}:0")])
    if is_admin:
        text += f"\n\n👑 Test ID: {test['id']}"
        rows += [[(f"➡️ {group_titles[gid]}", f"sg:{test['id']}:{i}")] for i, gid in enumerate(GROUP_IDS)]
        rows.append([("🗑 O'chirish", f"del:{test['id']}")])
    rows.append([("⬅️ Testlar", "tl:0")])
    return text, kb(rows)


# ───────────────────────── Dostup ─────────────────────────


async def has_access(user_id: int) -> bool:
    """Admin, qo'lda ruxsat berilganlar va ulangan guruhlar a'zolari kiradi. Bloklangan hech qachon kirmaydi."""
    if user_id == ADMIN_ID:
        return True
    status = user_status(user_id)
    if status == "denied":
        return False
    if status == "allowed":
        return True
    for gid in access_group_ids:
        member = await bot.get_chat_member(gid, user_id)
        if member.status in MEMBER_STATUSES or (member.status == "restricted" and member.is_member):
            return True
    return False


async def gate(user: User, reply) -> bool:
    """Ruxsat bo'lsa True. Bo'lmasa `reply` orqali tushuntirish yuboradi va False qaytaradi."""
    upsert_user(user)
    if await has_access(user.id):
        return True
    status = user_status(user.id)
    if status == "denied":
        await reply("⛔ Sizga bu botdan foydalanishga ruxsat berilmagan.")
    elif status == "pending":
        await reply("⏳ So'rovingiz adminga yuborilgan. Javobini kuting.")
    else:
        await reply(
            "🔒 Bu bot yopiq. Foydalanish uchun admindan ruxsat so'rang.",
            reply_markup=kb([[("📨 Ruxsat so'rash", "req")]]),
        )
    return False


# ───────────────────────── Guruh testi ─────────────────────────


async def countdown(chat_id: int, total: int):
    """Guruhga ogohlantirish yuborib, uni har soniyada teskari sanoq bilan yangilaydi."""
    msg = await bot.send_message(chat_id, countdown_text(total, COUNTDOWN_SECONDS))
    for left in range(COUNTDOWN_SECONDS - 1, -1, -1):
        await asyncio.sleep(1)
        await msg.edit_text(countdown_text(total, left))
    await asyncio.sleep(1)


async def send_group(status: Message, chat_id: int, test_id: int):
    """Bazadagi testni guruhga bittadan, har biri yopilgandan keyin yuboradi."""
    if sending.locked():
        await status.answer("⏳ Oldingi test hali yuborilmoqda. Tugashini kuting.")
        return

    async with sending:
        quizzes = load_questions(test_id)
        minutes = len(quizzes) * (QUESTION_SECONDS + GAP_SECONDS) // 60 + 1
        await status.answer(
            f"✅ {len(quizzes)} ta savol «{group_titles[chat_id]}» guruhiga yuborilmoqda.\n"
            f"Har biri {QUESTION_SECONDS} soniya, taxminan {minutes} daqiqa davom etadi."
        )

        # {user_id: {"name": ..., "correct": ..., "answered": ...}}
        scores: dict[int, dict] = {}
        poll_ids = []

        await countdown(chat_id, len(quizzes))

        for n, q in enumerate(quizzes, start=1):
            # Batch chegarasi: xato bo'lsa — qaysi savolda ekanini to'liq xabar qilib, to'xtaymiz
            try:
                sent = await bot.send_poll(
                    chat_id=chat_id,
                    question=q["question"],
                    options=q["options"],
                    type="quiz",
                    correct_option_id=q["correct"],
                    explanation=q["explanation"],
                    is_anonymous=False,
                    open_period=QUESTION_SECONDS,
                )
            except Exception as e:
                await status.answer(
                    f"⛔ {n}-savolni yuborishda xato ({n - 1} ta yuborildi), to'xtatildi.\n"
                    f"Operatsiya: send_poll\n{type(e).__name__}: {e}"
                )
                raise
            active_polls[sent.poll.id] = {
                "kind": "group",
                "correct": q["correct"],
                "question_id": q["id"],
                "scores": scores,
            }
            poll_ids.append(sent.poll.id)
            # Oxirgi savolni ham kutamiz — u yopilmaguncha javoblar kelib turadi
            await asyncio.sleep(QUESTION_SECONDS + GAP_SECONDS)

        for pid in poll_ids:
            del active_polls[pid]

        board = leaderboard(scores, len(quizzes))
        for part in split_message(board):
            await bot.send_message(chat_id, part)
        await status.answer(f"🎉 Tayyor! {len(quizzes)} ta quiz yuborildi.")
        for part in split_message(board):
            await status.answer(part)


# ───────────────────────── Shaxsiy test ─────────────────────────


# Boshqa variantlarga ishora qiladigan javoblar ("A va B", "barcha javoblar to'g'ri") — bunday savol aralashtirilmaydi
FIXED_ORDER_RE = re.compile(
    r"\b[A-D]\s*(?:va|yoki|,)\s*[A-D]\b|javoblar|variantlar|hammasi|yuqoridagi|javob yo'q|barcha javob|hamma javob",
    re.IGNORECASE,
)


def shuffled_options(q: dict) -> tuple[list, int]:
    """Variantlarni aralashtiradi. (variantlar, to'g'ri javobning yangi o'rni) qaytaradi."""
    options = q["options"]
    if any(FIXED_ORDER_RE.search(o) for o in options):
        return options, q["correct"]
    order = list(range(len(options)))
    random.shuffle(order)
    return [options[i] for i in order], order.index(q["correct"])


def report_button(question_id: int) -> InlineKeyboardMarkup:
    """Savol ostidagi shikoyat tugmasi (shaxsiy test va duelda)."""
    return kb([[("⚠️ Savolda xato bor", f"rp:{question_id}")]])


def numbered(question: str, n: int, total: int) -> str:
    """Savol oldiga [3/20] qo'shadi, agar Telegram limitiga sig'sa."""
    prefixed = f"[{n}/{total}] {question}"
    return prefixed if len(prefixed) <= MAX_QUESTION else question


async def run_private(user_id: int, title: str, questions: list):
    """Bitta foydalanuvchiga savollarni birin-ketin beradi. Javob berilishi bilan keyingisiga o'tadi."""
    session = sessions[user_id]
    total = len(questions)
    asked = right = missed_in_row = 0
    note = ""

    for n, q in enumerate(questions, start=1):
        event = asyncio.Event()
        options, correct = shuffled_options(q)
        sent = await bot.send_poll(
            chat_id=user_id,
            question=numbered(q["question"], n, total),
            options=options,
            type="quiz",
            correct_option_id=correct,
            explanation=q["explanation"],
            is_anonymous=False,
            open_period=PRIVATE_SECONDS,
            reply_markup=report_button(q["id"]),
        )
        info = {"kind": "private", "user_id": user_id, "chosen": None, "event": event}
        active_polls[sent.poll.id] = info
        session["event"], session["poll_id"] = event, sent.poll.id

        # Javob, /stop yoki vaqt tugashini kutamiz (asyncio.wait vaqt tugasa xato bermaydi)
        waiter = asyncio.create_task(event.wait())
        await asyncio.wait({waiter}, timeout=PRIVATE_SECONDS + 1)
        waiter.cancel()
        del active_polls[sent.poll.id]
        session["event"], session["poll_id"] = None, None

        if session["stop"]:
            note = "⏹ Test to'xtatildi.\n\n"
            break

        asked += 1
        if info["chosen"] is None:
            # Javobsiz qolgan savol xato hisoblanadi
            record_answer(user_id, q["id"], False)
            missed_in_row += 1
            if missed_in_row == PRIVATE_MAX_MISSED:
                note = f"⏹ Ketma-ket {PRIVATE_MAX_MISSED} ta savol javobsiz qoldi, test to'xtatildi.\n\n"
                break
        else:
            missed_in_row = 0
            ok = info["chosen"] == correct
            record_answer(user_id, q["id"], ok)
            right += ok
        await asyncio.sleep(PRIVATE_GAP)

    if asked == 0:
        await bot.send_message(user_id, note + MENU_TEXT, reply_markup=MENU)
        return

    with db:
        db.execute(
            "INSERT INTO results (user_id, title, correct, total, at) VALUES (?, ?, ?, ?, ?)",
            (user_id, title, right, asked, int(time.time())),
        )
    await bot.send_message(
        user_id,
        f"{note}🏁 {title}\n\n✅ To'g'ri: {right}/{asked} ({right * 100 // asked}%)\n❌ Xato: {asked - right}",
        reply_markup=MENU,
    )


def private_done(user_id: int, task: asyncio.Task):
    """Shaxsiy test tugaganda (yoki xato bilan to'xtaganda) holatni tozalaydi va xatoni to'liq logga yozadi."""
    session = sessions.pop(user_id)
    if session["poll_id"] is not None:
        active_polls.pop(session["poll_id"], None)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Shaxsiy testda xato (user_id=%s, operatsiya: run_private)", user_id, exc_info=task.exception())


def start_private(user_id: int, title: str, questions: list):
    leave_queue(user_id)
    session = {"stop": False, "event": None, "poll_id": None}
    sessions[user_id] = session
    task = asyncio.create_task(run_private(user_id, title, questions))
    session["task"] = task
    task.add_done_callback(partial(private_done, user_id))


# ───────────────────────── Duel ─────────────────────────


def background_done(task: asyncio.Task):
    """Fon vazifasi tugaganda havolasini o'chiradi, xato bo'lsa to'liq logga yozadi."""
    background.discard(task)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Fon vazifasida xato", exc_info=task.exception())


def spawn(coro) -> asyncio.Task:
    task = asyncio.create_task(coro)
    background.add(task)
    task.add_done_callback(background_done)
    return task


def leave_queue(user_id: int):
    """Odam raqib qidirayotgan bo'lsa, navbatdan chiqaradi."""
    if queue["user_id"] == user_id:
        queue["task"].cancel()
        queue["user_id"], queue["task"] = None, None


def drop_invites(user_id: int):
    """Odamning eski duel havolalarini bekor qiladi."""
    for code in [c for c, inv in invites.items() if inv["host"] == user_id]:
        del invites[code]


async def search_timeout(user_id: int):
    await asyncio.sleep(DUEL_SEARCH_SECONDS)
    if queue["user_id"] == user_id:
        queue["user_id"], queue["task"] = None, None
        await bot.send_message(
            user_id,
            "🔎 Hozir online raqib topilmadi. Keyinroq urinib ko'ring yoki do'stingizni havola orqali chaqiring.",
            reply_markup=MENU,
        )


async def run_duel(a: int, b: int, topic: str, questions: list):
    """Ikki o'yinchiga bir xil savollarni bir vaqtda beradi; ikkalasi javob bergach keyingisiga o'tadi."""
    players = (a, b)
    names = {uid: duel_profile(uid)["name"] for uid in players}
    total = len(questions)
    intro = (
        f"⚔️ Duel!\n\n{names[a]} 🆚 {names[b]}\n"
        f"Mavzu: {topic}\n{total} ta savol, har biriga {DUEL_SECONDS} soniya.\nTaslim bo'lish: /stop"
    )

    # 1-bosqich: ikkalasi ham "Tayyorman" ni bosmaguncha duel boshlanmaydi
    ready = {"left": len(players), "event": asyncio.Event()}
    cards = {}
    for uid in players:
        sessions[uid]["ready"], sessions[uid]["event"] = ready, ready["event"]
        cards[uid] = await bot.send_message(
            uid,
            f"{intro}\n\n👉 «Tayyorman» ni bosing ({DUEL_READY_SECONDS} soniya ichida). "
            f"Ikkalangiz bosgach, {DUEL_COUNTDOWN} soniyadan keyin boshlanadi.",
            reply_markup=kb([[("✅ Tayyorman", "dy")]]),
        )
    waiter = asyncio.create_task(ready["event"].wait())
    await asyncio.wait({waiter}, timeout=DUEL_READY_SECONDS)
    waiter.cancel()
    for uid in players:
        sessions[uid]["ready"], sessions[uid]["event"] = None, None

    absent = [uid for uid in players if sessions[uid]["stop"] or not sessions[uid]["is_ready"]]
    if absent:
        who = " va ".join(names[uid] for uid in absent)
        for uid in players:
            await cards[uid].edit_text(f"{intro}\n\n❌ Bekor qilindi.")
            await bot.send_message(
                uid, f"⚠️ Duel bekor qilindi: {who} tayyor bo'lmadi. Reyting o'zgarmadi.", reply_markup=MENU
            )
        return

    # 2-bosqich: ikkalasiga ko'rinadigan teskari sanoq
    for left in range(DUEL_COUNTDOWN, 0, -1):
        for uid in players:
            await cards[uid].edit_text(f"{intro}\n\n✅ Ikkalangiz tayyor.\n⏳ Boshlanishiga: {left}")
        await asyncio.sleep(1)
    for uid in players:
        await cards[uid].edit_text(f"{intro}\n\n🚀 Boshladik!")

    right = {a: 0, b: 0}
    spent = {a: 0.0, b: 0.0}   # to'g'ri javoblarga ketgan jami vaqt
    quitter = None

    for n, q in enumerate(questions, start=1):
        options, correct = shuffled_options(q)
        event = asyncio.Event()
        state = {"left": len(players), "event": event}
        infos = {}
        for uid in players:
            sent = await bot.send_poll(
                chat_id=uid,
                question=numbered(q["question"], n, total),
                options=options,
                type="quiz",
                correct_option_id=correct,
                explanation=q["explanation"],
                is_anonymous=False,
                open_period=DUEL_SECONDS,
                reply_markup=report_button(q["id"]),
            )
            infos[uid] = {
                "kind": "duel", "user_id": uid, "chosen": None, "at": None,
                "sent": time.monotonic(), "state": state, "poll_id": sent.poll.id,
            }
            active_polls[sent.poll.id] = infos[uid]
            sessions[uid]["event"], sessions[uid]["poll_id"] = event, sent.poll.id

        # Ikkalasining javobi, /stop yoki vaqt tugashini kutamiz
        waiter = asyncio.create_task(event.wait())
        await asyncio.wait({waiter}, timeout=DUEL_SECONDS + 1)
        waiter.cancel()
        for uid in players:
            del active_polls[infos[uid]["poll_id"]]
            sessions[uid]["event"], sessions[uid]["poll_id"] = None, None

        stopped = [uid for uid in players if sessions[uid]["stop"]]
        if stopped:
            quitter = stopped[0]
            break

        for uid in players:
            info = infos[uid]
            ok = info["chosen"] == correct
            record_answer(uid, q["id"], ok)
            if ok:
                right[uid] += 1
                spent[uid] += info["at"] - info["sent"]
        await asyncio.sleep(DUEL_GAP)

    if quitter is not None:
        winner = b if quitter == a else a
        reason = f"{names[quitter]} taslim bo'ldi."
    elif right[a] != right[b]:
        winner = a if right[a] > right[b] else b
        reason = ""
    elif right[a] > 0 and spent[a] != spent[b]:
        winner = a if spent[a] < spent[b] else b
        reason = "Ball teng, tezroq javob bergan yutdi."
    else:
        winner = None
        reason = ""

    change = finish_duel(a, b, right[a], right[b], winner)
    head = f"⚔️ Duel tugadi\n\n{names[a]}  {right[a]} : {right[b]}  {names[b]}\n"
    head += f"🏆 G'olib: {names[winner]}\n" if winner is not None else "🤝 Durang\n"
    if reason:
        head += reason + "\n"
    for uid in players:
        old, new = change[uid]
        await bot.send_message(
            uid,
            f"{head}\nDuel reytingingiz: {round(old)} → {round(new)} ({round(new) - round(old):+d})",
            reply_markup=MENU,
        )


async def duel_failed(user_id: int):
    await bot.send_message(user_id, "⚠️ Duel texnik sabab bilan to'xtadi, reyting o'zgarmadi.", reply_markup=MENU)


def duel_done(players: tuple, task: asyncio.Task):
    """Duel tugaganda ikkala o'yinchining holatini tozalaydi; xato bo'lsa logga yozib, ikkalasiga xabar beradi."""
    for uid in players:
        session = sessions.pop(uid)
        if session["poll_id"] is not None:
            active_polls.pop(session["poll_id"], None)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Duelda xato (o'yinchilar: %s, operatsiya: run_duel)", players, exc_info=task.exception())
        for uid in players:
            spawn(duel_failed(uid))


def start_duel(a: int, b: int, topic: str, questions: list):
    for uid in (a, b):
        leave_queue(uid)
        drop_invites(uid)
        sessions[uid] = {"stop": False, "event": None, "poll_id": None, "ready": None, "is_ready": False}
    task = asyncio.create_task(run_duel(a, b, topic, questions))
    for uid in (a, b):
        sessions[uid]["task"] = task
    task.add_done_callback(partial(duel_done, (a, b)))


async def join_duel(message: Message, code: str):
    """Duel havolasini bosgan odamni chaqirgan odam bilan duelga qo'shadi."""
    guest = message.from_user.id
    invite = invites.get(code)
    if invite is None:
        await message.answer("Bu duel havolasi eskirgan yoki bekor qilingan.", reply_markup=MENU)
        return
    host = invite["host"]
    if host == guest:
        await message.answer("Bu o'zingizning havolangiz. Uni do'stingizga yuboring.")
        return
    if guest in sessions:
        await message.answer("Avval joriy testni tugating yoki /stop yuboring, keyin havolani qayta bosing.")
        return
    if host in sessions:
        await message.answer("Raqibingiz hozir boshqa test yechmoqda. Birozdan keyin havolani qayta bosing.")
        return
    questions = duel_questions(invite["test_id"])
    if not questions:
        await message.answer("Bu mavzuda savollar topilmadi.", reply_markup=MENU)
        return
    start_duel(host, guest, invite["topic"], questions)


# ───────────────────────── Admin: testlar va ruxsatlar ─────────────────────────

# Admin buyruqlari faqat admin bilan shaxsiy chatda ishlaydi
PRIVATE = F.chat.type == "private"
PRIVATE_ADMIN = PRIVATE & (F.from_user.id == ADMIN_ID)
IS_ADMIN = F.from_user.id == ADMIN_ID


async def receive_tests(message: Message, text: str, title: str):
    """Testni tekshiradi va bazaga saqlaydi; keyin guruhga tashlash tugmalarini ko'rsatadi."""
    quizzes, errors = parse_quizzes(text)

    if errors:
        await message.answer("❌ Xatolar topildi, hech narsa saqlanmadi:\n\n" + "\n".join(errors[:40]))
        return
    if not quizzes:
        await message.answer("Test topilmadi.\n\n" + FORMAT_HELP)
        return

    test_id, replaced = save_test(title, quizzes)
    rows = [[(f"➡️ {group_titles[gid]}", f"sg:{test_id}:{i}")] for i, gid in enumerate(GROUP_IDS)]
    rows.append([("🗑 O'chirish", f"del:{test_id}")])
    rows.append(BACK_TO_MENU)
    await message.answer(
        f"💾 Saqlandi: «{title}» — {len(quizzes)} ta savol (ID {test_id})."
        + ("\nShu nomli eski test almashtirildi." if replaced else "")
        + "\n\nTest shaxsiy yechish uchun ochiq. Guruhga ham tashlaymi?",
        reply_markup=kb(rows),
    )


@dp.message(Command("id"), IS_ADMIN)
async def cmd_id(message: Message):
    await message.answer(f"Chat ID: {message.chat.id}")


@dp.message(Command("azolar"), PRIVATE_ADMIN)
async def cmd_members(message: Message):
    lines = []
    for status, head in (("pending", "⏳ Kutayotganlar"), ("allowed", "✅ Ruxsat berilganlar"), ("denied", "⛔ Bloklanganlar")):
        rows = db.execute("SELECT id, name FROM users WHERE status = ? ORDER BY name", (status,)).fetchall()
        lines.append(f"{head}: {len(rows)}")
        lines += [f"  {r['id']} — {r['name']}" for r in rows]
    lines.append("\nA'zolari avtomatik kiradigan guruhlar (bot admin bo'lganlari):")
    lines += [f"  {group_titles[gid]}" for gid in access_group_ids] or ["  yo'q"]
    for part in split_message("\n".join(lines)):
        await message.answer(part)


@dp.message(Command("qosh", "chiqar"), PRIVATE_ADMIN)
async def cmd_set_access(message: Message, command: CommandObject):
    arg = (command.args or "").strip()
    if not arg.isdigit():
        await message.answer(f"Foydalanuvchi ID sini yozing, masalan: /{command.command} 123456789")
        return
    if command.command == "qosh":
        set_status(int(arg), "allowed")
        await message.answer(f"✅ {arg} ga ruxsat berildi.")
    else:
        set_status(int(arg), "denied")
        await message.answer(f"⛔ {arg} bloklandi.")


@dp.message(Command("nom"), PRIVATE_ADMIN)
async def cmd_rename(message: Message, command: CommandObject):
    parts = (command.args or "").split(maxsplit=1)
    if len(parts) != 2 or not parts[0].isdigit():
        await message.answer("Masalan: /nom 5 Prokuratura to'g'risidagi qonun")
        return
    test = get_test(int(parts[0]))
    if test is None:
        await message.answer(f"ID {parts[0]} bilan faol test topilmadi.")
        return
    new_title = parts[1].strip()[:60]
    with db:
        db.execute("UPDATE tests SET title = ? WHERE id = ?", (new_title, test["id"]))
    await message.answer(f"✏️ «{test['title']}» → «{new_title}»")


def export_sqlite_snapshot() -> str:
    """Barcha jadvallarni vaqtinchalik .db fayliga ko'chirib, yo'lini qaytaradi."""
    if not db.is_pg:
        return DB_PATH
    snap_path = os.path.join(tempfile.gettempdir(), "quiz_backup.db")
    if os.path.exists(snap_path):
        os.remove(snap_path)
    snap = sqlite3.connect(snap_path)
    snap.executescript(SCHEMA_SQLITE)
    tables = (
        ("users", ("id", "name", "username", "status", "joined", "duel_rating", "duel_wins", "duel_losses", "duel_draws")),
        ("tests", ("id", "title", "active", "created")),
        ("questions", ("id", "test_id", "question", "options", "correct", "explanation")),
        ("answers", ("id", "user_id", "question_id", "correct", "at")),
        ("results", ("id", "user_id", "title", "correct", "total", "at")),
        ("reports", ("user_id", "question_id", "at")),
        ("duels", ("id", "a_id", "b_id", "a_score", "b_score", "winner_id", "at")),
    )
    with snap:
        for tbl, cols in tables:
            col_list = ", ".join(cols)
            placeholders = ", ".join("?" for _ in cols)
            rows = db.execute(f"SELECT {col_list} FROM {tbl}").fetchall()
            if rows:
                snap.executemany(
                    f"INSERT INTO {tbl} ({col_list}) VALUES ({placeholders})",
                    [tuple(r[c] for c in cols) for r in rows],
                )
    snap.close()
    return snap_path


def restore_from_sqlite(sqlite_file: str) -> str:
    """Admin yuborgan .db fayldagi ma'lumotlarni joriy bazaga yuklaydi."""
    src_db = sqlite3.connect(sqlite_file)
    src_db.row_factory = sqlite3.Row
    src_cols = {r["name"] for r in src_db.execute("PRAGMA table_info(users)")}
    with db:
        for r in src_db.execute("SELECT * FROM users"):
            db.execute(
                "INSERT INTO users (id, name, username, status, joined, duel_rating, duel_wins, duel_losses, duel_draws) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT(id) DO UPDATE SET "
                "name = excluded.name, username = excluded.username, status = excluded.status, "
                "duel_rating = excluded.duel_rating, duel_wins = excluded.duel_wins, "
                "duel_losses = excluded.duel_losses, duel_draws = excluded.duel_draws",
                (
                    r["id"], r["name"], r["username"], r["status"], r["joined"],
                    r["duel_rating"] if "duel_rating" in src_cols else ELO_START,
                    r["duel_wins"] if "duel_wins" in src_cols else 0,
                    r["duel_losses"] if "duel_losses" in src_cols else 0,
                    r["duel_draws"] if "duel_draws" in src_cols else 0,
                ),
            )
        for tbl, cols in (
            ("tests", ("id", "title", "active", "created")),
            ("questions", ("id", "test_id", "question", "options", "correct", "explanation")),
            ("answers", ("id", "user_id", "question_id", "correct", "at")),
            ("results", ("id", "user_id", "title", "correct", "total", "at")),
            ("duels", ("id", "a_id", "b_id", "a_score", "b_score", "winner_id", "at")),
        ):
            col_list = ", ".join(cols)
            placeholders = ", ".join("?" for _ in cols)
            rows = src_db.execute(f"SELECT {col_list} FROM {tbl}").fetchall()
            if rows:
                db.executemany(
                    f"INSERT INTO {tbl} ({col_list}) VALUES ({placeholders}) ON CONFLICT(id) DO NOTHING",
                    [tuple(r[c] for c in cols) for r in rows],
                )
        rep_rows = src_db.execute("SELECT user_id, question_id, at FROM reports").fetchall()
        if rep_rows:
            db.executemany(
                "INSERT INTO reports (user_id, question_id, at) VALUES (?, ?, ?) ON CONFLICT(user_id, question_id) DO NOTHING",
                [(r["user_id"], r["question_id"], r["at"]) for r in rep_rows],
            )
        if db.is_pg:
            for tbl in ("tests", "questions", "answers", "results", "duels"):
                db.execute(
                    f"SELECT setval(pg_get_serial_sequence('{tbl}', 'id'), "
                    f"COALESCE((SELECT MAX(id) FROM {tbl}), 1), (SELECT COUNT(*) > 0 FROM {tbl}))"
                )
    tests_n = db.execute("SELECT COUNT(*) AS n FROM tests WHERE active = 1").fetchone()["n"]
    users_n = db.execute("SELECT COUNT(*) AS n FROM users").fetchone()["n"]
    src_db.close()
    return f"✅ Baza tiklandi: {users_n} ta foydalanuvchi, {tests_n} ta faol test."


@dp.message(Command("baza"), PRIVATE_ADMIN)
async def cmd_backup(message: Message):
    path = export_sqlite_snapshot()
    await message.answer_document(FSInputFile(path), caption=f"Baza nusxasi — {datetime.now():%d.%m.%Y %H:%M}")


@dp.callback_query(F.data.regexp(r"^sg:\d+:\d+$"), IS_ADMIN)
async def cb_send_group(callback: CallbackQuery):
    _, test_id, idx = callback.data.split(":")
    test = get_test(int(test_id))
    if test is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    await send_group(callback.message, GROUP_IDS[int(idx)], test["id"])


@dp.callback_query(F.data.regexp(r"^del:\d+$"), IS_ADMIN)
async def cb_delete_test(callback: CallbackQuery):
    test = get_test(int(callback.data.split(":")[1]))
    if test is None:
        await callback.answer("Bu test allaqachon o'chirilgan.", show_alert=True)
        return
    with db:
        db.execute("UPDATE tests SET active = 0 WHERE id = ?", (test["id"],))
    await callback.answer("O'chirildi")
    await callback.message.edit_text(f"🗑 O'chirildi: «{test['title']}»", reply_markup=kb([BACK_TO_MENU]))


@dp.callback_query(F.data.regexp(r"^(ok|no):\d+$"), IS_ADMIN)
async def cb_decide_request(callback: CallbackQuery):
    action, user_id = callback.data.split(":")
    user_id = int(user_id)
    await callback.answer()
    if action == "ok":
        set_status(user_id, "allowed")
        await callback.message.edit_text(callback.message.text + "\n\n✅ Ruxsat berildi.")
        await bot.send_message(user_id, "✅ Sizga ruxsat berildi.\n\n" + MENU_TEXT, reply_markup=MENU)
    else:
        set_status(user_id, "denied")
        await callback.message.edit_text(callback.message.text + "\n\n⛔ Rad etildi.")
        await bot.send_message(user_id, "⛔ So'rovingiz rad etildi.")


# ───────────────────────── Foydalanuvchi ─────────────────────────


@dp.message(CommandStart(), PRIVATE)
async def cmd_start(message: Message, command: CommandObject):
    if not await gate(message.from_user, message.answer):
        return
    # Duel havolasi: t.me/bot?start=duel_KOD
    if command.args and command.args.startswith("duel_"):
        await join_duel(message, command.args.removeprefix("duel_"))
        return
    if message.from_user.id == ADMIN_ID:
        await message.answer(ADMIN_HELP)
    await message.answer("Assalomu alaykum! " + MENU_TEXT, reply_markup=MENU)


@dp.message(Command("stop"), PRIVATE)
async def cmd_stop(message: Message):
    session = sessions.get(message.from_user.id)
    if session is None:
        await message.answer("Hozir yechilayotgan test yo'q.")
        return
    session["stop"] = True
    if session["event"] is not None:
        session["event"].set()


@dp.message(F.document, PRIVATE_ADMIN)
async def handle_file(message: Message):
    fname = message.document.file_name.lower()
    if fname.endswith(".db"):
        file = await bot.download(message.document)
        tmp_db = os.path.join(tempfile.gettempdir(), "uploaded_quiz.db")
        with open(tmp_db, "wb") as out:
            out.write(file.read())
        summary = restore_from_sqlite(tmp_db)
        await message.answer(summary)
        return
    if not fname.endswith(".txt"):
        await message.answer("Faqat .txt yoki .db fayl qabul qilinadi.")
        return
    file = await bot.download(message.document)
    await receive_tests(message, file.read().decode("utf-8-sig"), title_from_filename(message.document.file_name))


@dp.message(F.text, ~F.text.startswith("/"), PRIVATE_ADMIN)
async def handle_text(message: Message):
    await receive_tests(message, message.text, f"Test {datetime.now():%d.%m %H:%M}")


@dp.message(PRIVATE)
async def handle_other(message: Message):
    """Shaxsiy chatdagi boshqa har qanday xabarga menyu ko'rsatiladi."""
    if await gate(message.from_user, message.answer):
        await message.answer(MENU_TEXT, reply_markup=MENU)


@dp.callback_query(F.data == "req")
async def cb_request_access(callback: CallbackQuery):
    user = callback.from_user
    upsert_user(user)
    status = user_status(user.id)
    if status == "pending":
        await callback.answer("So'rov allaqachon yuborilgan.", show_alert=True)
        return
    if status == "denied":
        await callback.answer("Sizga ruxsat berilmagan.", show_alert=True)
        return
    set_status(user.id, "pending")
    await callback.answer()
    await callback.message.edit_text("📨 So'rov adminga yuborildi. Javobini kuting.")
    username = f"@{user.username}" if user.username else "username yo'q"
    await bot.send_message(
        ADMIN_ID,
        f"📨 Ruxsat so'rovi\n\n{user.full_name}\n{username}\nID: {user.id}",
        reply_markup=kb([[("✅ Ruxsat berish", f"ok:{user.id}"), ("❌ Rad etish", f"no:{user.id}")]]),
    )


async def callback_gate(callback: CallbackQuery) -> bool:
    """Menyu tugmalari uchun dostup tekshiruvi."""
    if await gate(callback.from_user, callback.message.answer):
        return True
    await callback.answer()
    return False


@dp.callback_query(F.data == "m")
async def cb_menu(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    await callback.message.edit_text(MENU_TEXT, reply_markup=MENU)


@dp.callback_query(F.data.regexp(r"^tl:\d+$"))
async def cb_tests(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    if not list_tests():
        await callback.message.edit_text("Hozircha testlar yo'q.", reply_markup=kb([BACK_TO_MENU]))
        return
    page = int(callback.data.split(":")[1])
    await callback.message.edit_text("📚 Testni tanlang:", reply_markup=tests_keyboard(page))


@dp.callback_query(F.data.regexp(r"^t:\d+$"))
async def cb_test(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    test = get_test(int(callback.data.split(":")[1]))
    if test is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    text, markup = test_card(test, callback.from_user.id == ADMIN_ID)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data.regexp(r"^go:\d+:\d+$"))
async def cb_go(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return
    _, test_id, count = callback.data.split(":")
    test = get_test(int(test_id))
    if test is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    questions = load_questions(test["id"])
    random.shuffle(questions)
    if int(count) > 0:
        questions = questions[:int(count)]
    await callback.answer()
    await callback.message.edit_text(
        f"▶️ {test['title']} — {len(questions)} ta savol.\n"
        f"Har biriga {PRIVATE_SECONDS} soniya. To'xtatish uchun /stop"
    )
    start_private(user_id, test["title"], questions)


@dp.callback_query(F.data == "d")
async def cb_duel(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    text, markup = duel_menu(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data.regexp(r"^dt:\d+$"))
async def cb_duel_topics(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    page = int(callback.data.split(":")[1])
    await callback.message.edit_text("🔗 Duel mavzusini tanlang:", reply_markup=duel_topics_keyboard(page))


@dp.callback_query(F.data.regexp(r"^dn:\d+$"))
async def cb_duel_invite(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    test_id = int(callback.data.split(":")[1])
    topic = "Aralash"
    if test_id:
        test = get_test(test_id)
        if test is None:
            await callback.answer("Bu test o'chirilgan.", show_alert=True)
            return
        topic = test["title"]
    elif not list_tests():
        await callback.answer("Hozircha testlar yo'q.", show_alert=True)
        return

    drop_invites(user_id)
    code = secrets.token_urlsafe(6)
    invites[code] = {"host": user_id, "test_id": test_id, "topic": topic}
    link = f"https://t.me/{bot_info['username']}?start=duel_{code}"
    share = f"https://t.me/share/url?url={quote(link, safe='')}&text={quote('Men bilan duelga chiq! ⚔️')}"
    await callback.answer()
    await callback.message.edit_text(
        f"🔗 Duel havolasi tayyor\n\nMavzu: {topic}\n{link}\n\n"
        "Havolani do'stingizga yuboring. U bosishi bilan duel boshlanadi.\n"
        "Havola bir martalik; botdan foydalanishga ruxsati bor odamgina qo'shila oladi.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="📤 Do'stga yuborish", url=share)],
            [InlineKeyboardButton(text="❌ Bekor qilish", callback_data=f"dx:{code}")],
        ]),
    )


@dp.callback_query(F.data.regexp(r"^dx:[\w-]+$"))
async def cb_duel_cancel_invite(callback: CallbackQuery):
    code = callback.data.split(":", 1)[1]
    if code in invites and invites[code]["host"] == callback.from_user.id:
        del invites[code]
    await callback.answer("Bekor qilindi")
    text, markup = duel_menu(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data == "ds")
async def cb_duel_search(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return
    if queue["user_id"] == user_id:
        await callback.answer("Raqib allaqachon qidirilmoqda.", show_alert=True)
        return
    if not list_tests():
        await callback.answer("Hozircha testlar yo'q.", show_alert=True)
        return
    await callback.answer()

    if queue["user_id"] is None:
        queue["user_id"], queue["task"] = user_id, spawn(search_timeout(user_id))
        await callback.message.edit_text(
            f"🔎 Raqib qidirilmoqda… ({DUEL_SEARCH_SECONDS} soniyagacha)\n"
            "Kimdir «Raqib qidirish» ni bosishi bilan duel boshlanadi.",
            reply_markup=kb([[("❌ Bekor qilish", "dc")]]),
        )
        return

    opponent = queue["user_id"]
    await callback.message.edit_text("✅ Raqib topildi!")
    start_duel(opponent, user_id, "Aralash", duel_questions(0))


@dp.callback_query(F.data == "dc")
async def cb_duel_cancel_search(callback: CallbackQuery):
    leave_queue(callback.from_user.id)
    await callback.answer("Qidiruv bekor qilindi")
    text, markup = duel_menu(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data == "dy")
async def cb_duel_ready(callback: CallbackQuery):
    session = sessions.get(callback.from_user.id)
    if session is None or session.get("ready") is None:
        await callback.answer("Bu duel allaqachon boshlangan yoki bekor qilingan.", show_alert=True)
        return
    if session["is_ready"]:
        await callback.answer("Siz tayyorsiz, raqib kutilmoqda.")
        return
    ready = session["ready"]
    session["is_ready"] = True
    ready["left"] -= 1
    await callback.answer("Tayyor!")
    if ready["left"] == 0:
        # Ikkalasi ham tayyor — xabarni run_duel dagi teskari sanoq yangilaydi
        ready["event"].set()
        return
    await callback.message.edit_text(
        callback.message.text.split("\n\n👉")[0] + "\n\n✅ Siz tayyorsiz. Raqib kutilmoqda…"
    )


@dp.callback_query(F.data == "dr")
async def cb_duel_rating(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    text = duel_rating_text(callback.from_user.id)
    await callback.message.edit_text(split_message(text)[0], reply_markup=kb([[("⬅️ Duel", "d")]]))


@dp.callback_query(F.data.regexp(r"^rp:\d+$"))
async def cb_report(callback: CallbackQuery):
    """Foydalanuvchi savolda xato borligini bildiradi — savol to'liq holda adminga yuboriladi."""
    user = callback.from_user
    question_id = int(callback.data.split(":")[1])
    if db.execute("SELECT 1 FROM reports WHERE user_id = ? AND question_id = ?", (user.id, question_id)).fetchone():
        await callback.answer("Bu savol bo'yicha xabaringiz allaqachon yuborilgan.", show_alert=True)
        return
    row = db.execute(
        "SELECT q.*, t.title FROM questions q JOIN tests t ON t.id = q.test_id WHERE q.id = ?", (question_id,)
    ).fetchone()
    with db:
        db.execute(
            "INSERT INTO reports (user_id, question_id, at) VALUES (?, ?, ?)", (user.id, question_id, int(time.time()))
        )
    total = db.execute("SELECT COUNT(*) AS n FROM reports WHERE question_id = ?", (question_id,)).fetchone()["n"]
    await callback.answer("Rahmat! Xabaringiz adminga yuborildi.", show_alert=True)

    q = question_from_row(row)
    lines = [
        "⚠️ Savolda xato bor degan xabar",
        f"Kimdan: {user.full_name} (ID {user.id})",
        f"Test: {row['title']} (ID {row['test_id']})",
        f"Shu savol bo'yicha xabarlar: {total}",
        "",
        q["question"],
    ]
    lines += [f"{'✅' if i == q['correct'] else '▫️'} {chr(65 + i)}) {o}" for i, o in enumerate(q["options"])]
    if q["explanation"]:
        lines.append(f"Izoh: {q['explanation']}")
    await bot.send_message(ADMIN_ID, "\n".join(lines))


@dp.callback_query(F.data == "err")
async def cb_mistakes(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return
    questions = mistakes(user_id)
    if not questions:
        await callback.answer("Tuzatilmagan xatolaringiz yo'q 🎉", show_alert=True)
        return
    left = len(questions)
    random.shuffle(questions)
    questions = questions[:MISTAKES_BATCH]
    await callback.answer()
    await callback.message.edit_text(
        f"🔁 Xatolar ustida ishlash — {len(questions)} ta savol (jami xatolar: {left}).\n"
        f"To'g'ri yechilgan savol ro'yxatdan chiqadi. To'xtatish uchun /stop"
    )
    start_private(user_id, "Xatolar ustida ishlash", questions)


@dp.callback_query(F.data.regexp(r"^r:[aw]$"))
async def cb_rating(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    if callback.data == "r:a":
        text = rating_text(rating_rows(0), "Umumiy reyting", callback.from_user.id)
        switch = ("📅 Haftalik", "r:w")
    else:
        week_ago = int(time.time()) - 7 * 24 * 3600
        text = rating_text(rating_rows(week_ago), "Haftalik reyting (oxirgi 7 kun)", callback.from_user.id)
        switch = ("🏆 Umumiy", "r:a")
    await callback.message.edit_text(text, reply_markup=kb([[switch], BACK_TO_MENU]))


@dp.callback_query(F.data == "me")
async def cb_stats(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    text = stats_text(callback.from_user.id)
    await callback.message.edit_text(split_message(text)[0], reply_markup=kb([BACK_TO_MENU]))


@dp.poll_answer()
async def on_answer(answer: PollAnswer):
    info = active_polls.get(answer.poll_id)
    if info is None or not answer.option_ids or answer.user is None:
        return
    user = answer.user

    if info["kind"] == "duel":
        if user.id == info["user_id"] and info["chosen"] is None:
            info["chosen"], info["at"] = answer.option_ids[0], time.monotonic()
            info["state"]["left"] -= 1
            if info["state"]["left"] == 0:
                info["state"]["event"].set()
        return

    if info["kind"] == "private":
        # Natija run_private ichida yoziladi; bu yerda faqat tanlov saqlanib, kutish to'xtatiladi
        if user.id == info["user_id"] and info["chosen"] is None:
            info["chosen"] = answer.option_ids[0]
            info["event"].set()
        return

    ok = answer.option_ids[0] == info["correct"]
    s = info["scores"].setdefault(user.id, {"name": user.full_name, "correct": 0, "answered": 0})
    s["answered"] += 1
    s["correct"] += ok
    # Guruhdagi javoblar ham umumiy reytingga kiradi
    upsert_user(user)
    record_answer(user.id, info["question_id"], ok)


class HealthCheckHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"OK")

    def log_message(self, format, *args):
        return


def keep_alive():
    port = int(os.environ.get("PORT", 8080))
    server = HTTPServer(("0.0.0.0", port), HealthCheckHandler)
    server.serve_forever()


async def main():
    logging.basicConfig(level=logging.INFO)
    threading.Thread(target=keep_alive, daemon=True).start()
    me = await bot.me()
    bot_info["username"] = me.username
    # Ishga tushishda har bir guruhni tekshiramiz: bot guruhda bo'lmasa, shu yerda aniq xato chiqadi
    for gid in GROUP_IDS:
        chat = await bot.get_chat(gid)
        member = await bot.get_chat_member(gid, me.id)
        group_titles[gid] = chat.title or str(gid)
        if member.status == "administrator":
            access_group_ids.append(gid)
            logging.info("Guruh ulandi: %s (%s) — test tashlash va a'zolariga dostup", chat.title, gid)
        else:
            # Admin bo'lmagan guruhda a'zolikni ishonchli tekshirib bo'lmaydi — u faqat test tashlash uchun ishlatiladi
            logging.warning(
                "Guruh ulandi: %s (%s) — faqat test tashlash. Bot admin emas (holati: %s), a'zolariga dostup berilmaydi",
                chat.title, gid, member.status,
            )
    logging.info("Baza: %s, faol testlar: %s", "PostgreSQL" if db.is_pg else DB_PATH, len(list_tests()))
    # poll_answer yangilanishlari reyting uchun kerak — aniq so'raymiz
    await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())


if __name__ == "__main__":
    asyncio.run(main())
