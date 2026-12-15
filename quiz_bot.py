"""
Telegram Quiz Bot — 3-versiya (Takomillashtirilgan).

Nimalar qila oladi:
  • Admin yuborgan .txt testni bazaga saqlaydi va guruhga vaqtli quiz (yoki aralash quiz) qilib tashlaydi.
  • Guruhda istalgan ishtirokchi /test, /aralash yoki botdagi «Guruhda yechish» tugmasi bilan test boshlaydi (/stop to'xtatadi).
  • Guruhda /hamma — bot biladigan barcha a'zolarni belgilab chaqiradi (faqat adminlar).
  • Ruxsati bor foydalanuvchilar shaxsiy xabarda testlarni mustaqil yechadi, 30 talik Imtihon topshiradi.
  • Test yakunida xatolar tahlili ("Xatolarni ko'rish") va zaif mavzular mashqi.
  • Aqlli statistika (kuchli/o'rtacha/zaif mavzular), darajalar (Talaba -> Akademik), yutuqlar va kunlik seriya.
  • Aqlli takrorlash tizimi (1 -> 3 -> 7 kun oralig'ida xatolar ustida ishlash).
  • Kunlik eslatmalar (foydalanuvchi tanlagan soatda, Toshkent vaqti UTC+5 bo'yicha).
  • Avtomatik kunlik tarqatish: har kuni 09:00 da eslatma va 12:00 da kun savoli (reytingga ta'sir qilmaydi).
  • 1vs1 duel: shaxsiy havola, online raqib qidirish yoki guruh ichida /duel orqali tezkor chaqiruv.
  • Admin paneli: bot ichida savol qo'shish, tahrirlash, o'chirish, mavzu qidirish va /hisobot.

Baza: DATABASE_URL berilsa PostgreSQL (Neon/Supabase) ishlatiladi, aks holda lokal quiz.db (SQLite).
"""

import asyncio
import html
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
from datetime import datetime, timedelta, timezone
from functools import partial
from http.server import BaseHTTPRequestHandler, HTTPServer
from urllib.parse import quote

from aiogram import Bot, Dispatcher, F
from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError, TelegramRetryAfter
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.types import (
    BotCommand,
    BotCommandScopeAllChatAdministrators,
    BotCommandScopeAllGroupChats,
    BotCommandScopeAllPrivateChats,
    BotCommandScopeChat,
    CallbackQuery,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    PollAnswer,
    User,
)

BOT_TOKEN = os.environ["BOT_TOKEN"]
EXTRA_GROUP_IDS = [
    -1004357418763,
    -1003932125038,
    -1004329895291,
]
_env_ids = [int(x) for x in os.environ.get("GROUP_ID", "").split(",") if x.strip()]
GROUP_IDS = list(dict.fromkeys(_env_ids + EXTRA_GROUP_IDS))
ADMIN_ID = int(os.environ["ADMIN_ID"])
DB_PATH = os.environ.get("DB_PATH") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "quiz.db")
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()

# Toshkent vaqti (UTC+5)
UZ_TZ = timezone(timedelta(hours=5))

# Vaqt va son cheklovlari
QUESTION_SECONDS = 25
COUNTDOWN_SECONDS = 10
GAP_SECONDS = 2
PRIVATE_SECONDS = 25
PRIVATE_GAP = 2
PRIVATE_MAX_MISSED = 3
MISTAKES_BATCH = 20
EXAM_QUESTIONS = 30
WEAK_BATCH = 20
GROUP_MIXED_DEFAULT = 20
# Aralash testda oddiy ishtirokchi uchun eng ko'p savol (bitta mavzuda «Hammasi» ham bor)
GROUP_MAX_USER_QUESTIONS = 30

# /hamma: bitta xabarda nechta odam belgilanadi (ko'pi bo'lsa Telegram hammasiga bildirishnoma bermaydi)
MENTIONS_PER_MESSAGE = 5
# Guruhga daqiqasiga 20 tagacha xabar yuborish mumkin
MENTION_PAUSE = 3

# Avtomatik kunlik xabarlar (Toshkent soati)
DAILY_REMINDER_HOUR = 9
DAILY_QUESTION_HOUR = 12
# Bot shu soatda o'chiq bo'lsa, necha soatgacha kechikib yuborish mumkin
DAILY_GRACE_HOURS = 2
# Xabarlar orasidagi pauza (Telegram: soniyasiga 30 tagacha)
DAILY_SEND_PAUSE = 0.05

# Aqlli takrorlash bosqichlari (kunlarda): 1 kun -> 3 kun -> 7 kun
STAGE_DAYS = (1, 3, 7)

# Duel sozlamalari
DUEL_QUESTIONS = 10
DUEL_SECONDS = 25
DUEL_GAP = 2
DUEL_READY_SECONDS = 30
DUEL_COUNTDOWN = 5
DUEL_SEARCH_SECONDS = 120
ELO_START = 1000
ELO_K = 32

# Ro'yxatlar
TESTS_PER_PAGE = 8
QUESTIONS_PER_PAGE = 8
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

# Darajalar (birinchi urinishdagi to'g'ri javoblar bo'yicha)
RANKS = [
    (0, "🎓 Talaba"),
    (50, "⚖️ Yurist"),
    (150, "🛡 Advokat"),
    (350, "🏛 Prokuror"),
    (700, "👨\u200d⚖️ Sudya"),
    (1500, "👑 Akademik"),
]

bot = Bot(BOT_TOKEN)
dp = Dispatcher()

# Guruhlarda hozir ketayotgan testlar: {chat_id: {"starter_id", "stop_event"}}
group_runs: dict[int, dict] = {}
# Ochiq quizlar: {poll_id: {"kind": "group" | "private" | "duel", ...}}
active_polls: dict[str, dict] = {}
# Shaxsiy test yechayotganlar: {user_id: {"stop", "event", "poll_id", "task"}}
sessions: dict[int, dict] = {}
# Shaxsiy duel havolalari: {kod: {"host": user_id, "test_id": int, "topic": str}}
invites: dict[str, dict] = {}
# Guruh ichidagi tezkor duel chaqiruvlari: {kod: {"host": int, "host_name": str, "chat_id": int}}
group_duels: dict[str, dict] = {}
# Online raqib kutayotgan odam
queue: dict = {"user_id": None, "task": None}
# Fon vazifalari
background: set = set()
# Bot username
bot_info: dict = {"username": ""}
# Guruh nomlari: {group_id: title}
group_titles: dict[int, str] = {}
# Bot admin bo'lgan guruhlar
access_group_ids: list[int] = []
# Hozir /hamma ishlayotgan guruhlar
tagging: set[int] = set()
# Bazaga yozib bo'lingan guruh a'zolari: {(chat_id, user_id): ism}
seen_members: dict[tuple[int, int], str] = {}
# Oxirgi testdagi xatolar tahlili uchun: {user_id: [dict, ...]}
last_wrong: dict[int, list] = {}
# Admin savol tahrirlash/qo'shish holati: {admin_id: dict}
admin_state: dict[int, dict] = {}
# Test qidirish rejimida turgan foydalanuvchilar
search_wait: set[int] = set()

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
    "/hisobot — oxirgi 7 kunlik faollik hisoboti\n"
    "/baza — baza faylining nusxasi\n"
    "/sinov — 09:00 eslatma va 12:00 kun savolini sinab ko'rish\n"
    "/test — guruhda mavzu tanlab test boshlash\n"
    "/aralash 20 — guruhda 20 ta aralash test boshlash\n"
    "/hamma Test boshlanyapti! — guruhda hammani belgilash (guruh adminlari ham ishlata oladi)\n\n"
    "Test qo'shish uchun .txt fayl yuboring.\n\n" + FORMAT_HELP
)


# ───────────────────────── Vaqt yordamchilari (UTC+5) ─────────────────────────


def uz_now() -> datetime:
    return datetime.now(UZ_TZ)


def uz_today_str() -> str:
    return uz_now().strftime("%Y-%m-%d")


def uz_yesterday_str() -> str:
    return (uz_now() - timedelta(days=1)).strftime("%Y-%m-%d")


def uz_today_start_ts() -> int:
    now = uz_now()
    midnight = now.replace(hour=0, minute=0, second=0, microsecond=0)
    return int(midnight.timestamp())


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
    duel_draws INTEGER NOT NULL DEFAULT 0,
    streak_days INTEGER NOT NULL DEFAULT 0,
    best_streak INTEGER NOT NULL DEFAULT 0,
    last_active_day TEXT,
    reminder_hour INTEGER,
    last_reminded_day TEXT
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
CREATE TABLE IF NOT EXISTS spaced_reviews (
    user_id INTEGER NOT NULL,
    question_id INTEGER NOT NULL,
    stage INTEGER NOT NULL DEFAULT 0,
    due_at INTEGER NOT NULL,
    PRIMARY KEY (user_id, question_id)
);
CREATE TABLE IF NOT EXISTS group_members (
    chat_id INTEGER NOT NULL,
    user_id INTEGER NOT NULL,
    name TEXT NOT NULL,
    PRIMARY KEY (chat_id, user_id)
);
CREATE TABLE IF NOT EXISTS daily_sent (
    sent_key TEXT PRIMARY KEY,
    question_id INTEGER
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
    duel_draws INTEGER NOT NULL DEFAULT 0,
    streak_days INTEGER NOT NULL DEFAULT 0,
    best_streak INTEGER NOT NULL DEFAULT 0,
    last_active_day TEXT,
    reminder_hour INTEGER,
    last_reminded_day TEXT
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
CREATE TABLE IF NOT EXISTS spaced_reviews (
    user_id BIGINT NOT NULL,
    question_id INTEGER NOT NULL,
    stage INTEGER NOT NULL DEFAULT 0,
    due_at BIGINT NOT NULL,
    PRIMARY KEY (user_id, question_id)
);
CREATE TABLE IF NOT EXISTS group_members (
    chat_id BIGINT NOT NULL,
    user_id BIGINT NOT NULL,
    name TEXT NOT NULL,
    PRIMARY KEY (chat_id, user_id)
);
CREATE TABLE IF NOT EXISTS daily_sent (
    sent_key TEXT PRIMARY KEY,
    question_id INTEGER
);
"""

USER_EXTRA_COLS = (
    ("duel_rating", f"REAL NOT NULL DEFAULT {ELO_START}", f"DOUBLE PRECISION NOT NULL DEFAULT {ELO_START}"),
    ("duel_wins", "INTEGER NOT NULL DEFAULT 0", "INTEGER NOT NULL DEFAULT 0"),
    ("duel_losses", "INTEGER NOT NULL DEFAULT 0", "INTEGER NOT NULL DEFAULT 0"),
    ("duel_draws", "INTEGER NOT NULL DEFAULT 0", "INTEGER NOT NULL DEFAULT 0"),
    ("streak_days", "INTEGER NOT NULL DEFAULT 0", "INTEGER NOT NULL DEFAULT 0"),
    ("best_streak", "INTEGER NOT NULL DEFAULT 0", "INTEGER NOT NULL DEFAULT 0"),
    ("last_active_day", "TEXT", "TEXT"),
    ("reminder_hour", "INTEGER", "INTEGER"),
    ("last_reminded_day", "TEXT", "TEXT"),
)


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
            for name, _, pg_ddl in USER_EXTRA_COLS:
                self.conn.execute(f"ALTER TABLE users ADD COLUMN IF NOT EXISTS {name} {pg_ddl}")
            return
        self.conn.executescript(SCHEMA_SQLITE)
        cols = {r["name"] for r in self.conn.execute("PRAGMA table_info(users)")}
        for name, sq_ddl, _ in USER_EXTRA_COLS:
            if name not in cols:
                self.conn.execute(f"ALTER TABLE users ADD COLUMN {name} {sq_ddl}")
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


def update_streak(user_id: int):
    """Kunlik test yechish seriyasini (streak) Toshkent vaqti bo'yicha yangilaydi."""
    row = db.execute("SELECT streak_days, best_streak, last_active_day FROM users WHERE id = ?", (user_id,)).fetchone()
    if row is None:
        return
    today = uz_today_str()
    if row["last_active_day"] == today:
        return
    yesterday = uz_yesterday_str()
    new_streak = (row["streak_days"] or 0) + 1 if row["last_active_day"] == yesterday else 1
    best = max(row["best_streak"] or 0, new_streak)
    db.execute(
        "UPDATE users SET streak_days = ?, best_streak = ?, last_active_day = ? WHERE id = ?",
        (new_streak, best, today, user_id),
    )


def save_test(title: str, quizzes: list) -> tuple[int, bool]:
    """Testni saqlaydi. Shu nomli eski test bo'lsa, u arxivlanadi."""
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
    d = {
        "id": row["id"],
        "test_id": row["test_id"],
        "question": row["question"],
        "options": json.loads(row["options"]),
        "correct": row["correct"],
        "explanation": row["explanation"],
    }
    if "topic" in row.keys():
        d["topic"] = row["topic"]
    return d


def load_questions(test_id: int) -> list:
    rows = db.execute("SELECT * FROM questions WHERE test_id = ? ORDER BY id", (test_id,)).fetchall()
    return [question_from_row(r) for r in rows]


def load_mixed_questions(limit: int, test_ids: list[int] | None = None) -> list:
    """Faol testlardan tasodifiy savollar yig'adi (mavzu nomi bilan)."""
    if test_ids:
        placeholders = ", ".join("?" for _ in test_ids)
        rows = db.execute(
            f"SELECT q.*, t.title AS topic FROM questions q JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            f"WHERE t.id IN ({placeholders}) ORDER BY RANDOM() LIMIT ?",
            (*test_ids, limit),
        ).fetchall()
    else:
        rows = db.execute(
            "SELECT q.*, t.title AS topic FROM questions q JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            "ORDER BY RANDOM() LIMIT ?",
            (limit,),
        ).fetchall()
    return [question_from_row(r) for r in rows]


def get_test(test_id: int):
    return db.execute(
        "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t LEFT JOIN questions q ON q.test_id = t.id "
        "WHERE t.id = ? AND t.active = 1 GROUP BY t.id, t.title",
        (test_id,),
    ).fetchone()


def list_tests(query: str = "") -> list:
    if query.strip():
        like = f"%{query.strip().lower()}%"
        return db.execute(
            "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t JOIN questions q ON q.test_id = t.id "
            "WHERE t.active = 1 AND LOWER(t.title) LIKE ? GROUP BY t.id, t.title ORDER BY t.title",
            (like,),
        ).fetchall()
    return db.execute(
        "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t JOIN questions q ON q.test_id = t.id "
        "WHERE t.active = 1 GROUP BY t.id, t.title ORDER BY t.title"
    ).fetchall()


def record_answer(user_id: int, question_id: int, correct: bool, is_review: bool = False):
    """Javobni bazaga yozadi, kunlik seriyani va aqlli takrorlash (1-3-7 kun) jadvalini yangilaydi."""
    now = int(time.time())
    with db:
        db.execute(
            "INSERT INTO answers (user_id, question_id, correct, at) VALUES (?, ?, ?, ?)",
            (user_id, question_id, int(correct), now),
        )
        update_streak(user_id)
        if not correct:
            due = now + STAGE_DAYS[0] * 86400
            db.execute(
                "INSERT INTO spaced_reviews (user_id, question_id, stage, due_at) VALUES (?, ?, 0, ?) "
                "ON CONFLICT(user_id, question_id) DO UPDATE SET stage = 0, due_at = excluded.due_at",
                (user_id, question_id, due),
            )
        else:
            rev = db.execute(
                "SELECT stage, due_at FROM spaced_reviews WHERE user_id = ? AND question_id = ?",
                (user_id, question_id),
            ).fetchone()
            if rev is not None and (is_review or rev["due_at"] <= now):
                next_stage = rev["stage"] + 1
                if next_stage >= len(STAGE_DAYS):
                    db.execute(
                        "DELETE FROM spaced_reviews WHERE user_id = ? AND question_id = ?",
                        (user_id, question_id),
                    )
                else:
                    due = now + STAGE_DAYS[next_stage] * 86400
                    db.execute(
                        "UPDATE spaced_reviews SET stage = ?, due_at = ? WHERE user_id = ? AND question_id = ?",
                        (next_stage, due, user_id, question_id),
                    )


def sync_legacy_mistakes(user_id: int):
    """Avval xato qilingan, lekin spaced_reviews ga kirmagan savollarni jadvalga qo'shadi."""
    now = int(time.time())
    rows = db.execute(
        "SELECT q.id FROM answers a "
        "JOIN questions q ON q.id = a.question_id "
        "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
        "WHERE a.correct = 0 AND a.id IN (SELECT MAX(id) FROM answers WHERE user_id = ? GROUP BY question_id) "
        "AND NOT EXISTS (SELECT 1 FROM spaced_reviews sr WHERE sr.user_id = ? AND sr.question_id = q.id)",
        (user_id, user_id),
    ).fetchall()
    if rows:
        with db:
            db.executemany(
                "INSERT INTO spaced_reviews (user_id, question_id, stage, due_at) VALUES (?, ?, 0, ?) "
                "ON CONFLICT(user_id, question_id) DO NOTHING",
                [(user_id, r["id"], now) for r in rows],
            )


def due_reviews(user_id: int, include_upcoming: bool = False) -> list:
    """Aqlli takrorlash navbatidagi savollar."""
    sync_legacy_mistakes(user_id)
    now = int(time.time())
    if include_upcoming:
        rows = db.execute(
            "SELECT q.*, sr.stage FROM spaced_reviews sr "
            "JOIN questions q ON q.id = sr.question_id "
            "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            "WHERE sr.user_id = ? ORDER BY sr.due_at ASC",
            (user_id,),
        ).fetchall()
    else:
        rows = db.execute(
            "SELECT q.*, sr.stage FROM spaced_reviews sr "
            "JOIN questions q ON q.id = sr.question_id "
            "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            "WHERE sr.user_id = ? AND sr.due_at <= ? ORDER BY sr.due_at ASC",
            (user_id, now),
        ).fetchall()
    return [question_from_row(r) for r in rows]


def review_summary(user_id: int) -> tuple[int, int, int | None]:
    """(bugungi_soni, rejadagi_soni, eng_yaqin_due_at) qaytaradi."""
    sync_legacy_mistakes(user_id)
    now = int(time.time())
    due_n = db.execute(
        "SELECT COUNT(*) AS n FROM spaced_reviews sr "
        "JOIN questions q ON q.id = sr.question_id "
        "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
        "WHERE sr.user_id = ? AND sr.due_at <= ?",
        (user_id, now),
    ).fetchone()["n"]
    up = db.execute(
        "SELECT COUNT(*) AS n, MIN(sr.due_at) AS next_due FROM spaced_reviews sr "
        "JOIN questions q ON q.id = sr.question_id "
        "JOIN tests t ON t.id = q.test_id AND t.active = 1 "
        "WHERE sr.user_id = ? AND sr.due_at > ?",
        (user_id, now),
    ).fetchone()
    return due_n, up["n"], up["next_due"]


def duel_questions(test_id: int) -> list:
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
    return db.execute(
        "SELECT u.id, u.name, SUM(a.correct) AS pts, COUNT(*) AS tried "
        "FROM answers a JOIN users u ON u.id = a.user_id "
        "WHERE a.at >= ? AND a.id IN (SELECT MIN(id) FROM answers GROUP BY user_id, question_id) "
        "GROUP BY u.id, u.name HAVING SUM(a.correct) > 0 ORDER BY pts DESC, tried ASC, u.name",
        (since,),
    ).fetchall()


def rank_for_points(pts: int) -> tuple[str, str | None, int]:
    """(joriy_unvon, keyingi_unvon_yoki_None, qolgan_ball) qaytaradi."""
    cur_title = RANKS[0][1]
    next_info = (None, 0)
    for i, (threshold, title) in enumerate(RANKS):
        if pts >= threshold:
            cur_title = title
            if i + 1 < len(RANKS):
                nxt_thr, nxt_title = RANKS[i + 1]
                next_info = (nxt_title, nxt_thr - pts)
            else:
                next_info = (None, 0)
    return cur_title, next_info[0], next_info[1]


def user_badges(user_id: int, right_first: int, best_streak: int, duel_wins: int) -> list[str]:
    """Foydalanuvchi qo'lga kiritgan yutuq nishonlarini qaytaradi."""
    badges = []
    if right_first >= 1:
        badges.append("🎯 Birinchi qadam")
    if right_first >= 100:
        badges.append("📚 Bilimdon (100+)")
    if right_first >= 500:
        badges.append("🧠 Ekspert (500+)")
    if best_streak >= 7:
        badges.append("🔥 Barqaror (7 kun)")
    if best_streak >= 30:
        badges.append("💎 Temir intizom (30 kun)")
    perfect = db.execute(
        "SELECT 1 FROM results WHERE user_id = ? AND total >= 10 AND correct = total LIMIT 1", (user_id,)
    ).fetchone()
    if perfect:
        badges.append("💯 Snayper (100%)")
    if duel_wins >= 1:
        badges.append("⚔️ Duelchi")
    if duel_wins >= 10:
        badges.append("🏆 Gladiator (10+ g'alaba)")
    return badges


# ───────────────────────── Matn va tugmalar ─────────────────────────


def kb(rows: list) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[[InlineKeyboardButton(text=t, callback_data=d) for t, d in row] for row in rows]
    )


MENU_TEXT = "Bo'limni tanlang:"
MENU = kb([
    [("📚 Testlar", "tl:0"), ("🎯 Imtihon (30 ta)", "exam")],
    [("⚔️ Duel", "d"), ("🔁 Xatolarim", "err")],
    [("🏆 Reyting", "r:a"), ("📊 Natijalarim", "me")],
    [("⏰ Eslatma", "rem")],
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


def format_question_block(q: dict) -> str:
    """Savolni tahrirlash uchun .txt formatida matnga aylantiradi."""
    lines = [q["question"]]
    for i, opt in enumerate(q["options"]):
        prefix = "*" if i == q["correct"] else ""
        lines.append(f"{prefix}{chr(65 + i)}) {opt}")
    if q.get("explanation"):
        lines.append(f"Izoh: {q['explanation']}")
    return "\n".join(lines)


def title_from_filename(file_name: str) -> str:
    name = re.sub(r"\.txt$", "", file_name, flags=re.IGNORECASE)
    name = re.sub(r"[_\s]*test$", "", name, flags=re.IGNORECASE)
    name = name.replace("_", " ").strip()[:60]
    return name[:1].upper() + name[1:] if name else "Test"


def split_message(text: str) -> list[str]:
    parts, cur = [], ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > MAX_MESSAGE:
            if cur:
                parts.append(cur)
            cur = ""
        cur += line + "\n"
    if cur:
        parts.append(cur)
    return parts or [text[:MAX_MESSAGE]]


def countdown_text(total: int, left: int, label: str = "") -> str:
    title_line = f"📚 Mavzu: {label}\n" if label else ""
    head = (
        f"📢 DIQQAT! Test boshlanmoqda!\n\n"
        f"{title_line}"
        f"📋 Savollar soni: {total} ta\n"
        f"⏱ Har bir savolga: {QUESTION_SECONDS} soniya\n\n"
    )
    if left > 0:
        return head + f"⏳ Boshlanishiga: {left}"
    return head + "🚀 BOSHLADIK!"


def leaderboard(scores: dict, total: int, label: str = "") -> str:
    head = f"🏆 NATIJALAR ({label}) — {total} ta savol\n" if label else f"🏆 NATIJALAR — {total} ta savol\n"
    if not scores:
        return f"🏁 Test tugadi ({total} ta savol).\nHech kim javob bermadi."

    ranked = sorted(scores.values(), key=lambda s: (-s["correct"], -s["answered"], s["name"]))
    lines = [head]
    place, prev = 0, None
    for i, s in enumerate(ranked):
        if s["correct"] != prev:
            place, prev = i + 1, s["correct"]
        mark = MEDALS[place - 1] if place <= 3 else f"{place}."
        lines.append(f"{mark} {s['name']} — {s['correct']}/{total}")
    lines.append(f"\n👥 Ishtirokchilar: {len(ranked)}")
    return "\n".join(lines)


def rating_text(rows: list, title: str, me_id: int) -> str:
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


def progress_bar(pct: int) -> str:
    filled = round(pct / 10)
    return "▰" * filled + "▱" * (10 - filled)


def user_topic_stats(user_id: int) -> list:
    return db.execute(
        "SELECT t.id AS test_id, t.title, SUM(a.correct) AS c, COUNT(*) AS n "
        "FROM answers a JOIN questions q ON q.id = a.question_id JOIN tests t ON t.id = q.test_id AND t.active = 1 "
        "WHERE a.id IN (SELECT MIN(id) FROM answers WHERE user_id = ? GROUP BY question_id) "
        "GROUP BY t.id, t.title ORDER BY 1.0 * SUM(a.correct) / COUNT(*) ASC",
        (user_id,),
    ).fetchall()


def stats_view(user_id: int) -> tuple[str, InlineKeyboardMarkup]:
    u = db.execute(
        "SELECT streak_days, best_streak, last_active_day, duel_wins FROM users WHERE id = ?", (user_id,)
    ).fetchone()
    per_test = user_topic_stats(user_id)
    if not per_test:
        return (
            "📊 Natijalarim\n\n🎓 Daraja: Talaba (0 ball)\n🔥 Kunlik seriya: 0 kun\n\nSiz hali test yechmagansiz.",
            kb([BACK_TO_MENU]),
        )

    tried = sum(r["n"] for r in per_test)
    right = sum(r["c"] for r in per_test)
    due_n, up_n, _ = review_summary(user_id)
    cur_rank, next_rank, rem_pts = rank_for_points(right)

    # Agar kecha yoki bugun faol bo'lmagan bo'lsa, joriy seriya 0 ko'rinadi
    today, yesterday = uz_today_str(), uz_yesterday_str()
    active_streak = (u["streak_days"] or 0) if (u and u["last_active_day"] in (today, yesterday)) else 0
    best_streak = max((u["best_streak"] or 0) if u else 0, active_streak)
    duel_wins = (u["duel_wins"] or 0) if u else 0
    badges = user_badges(user_id, right, best_streak, duel_wins)

    rank_line = f"{cur_rank} ({right} ball)"
    if next_rank:
        rank_line += f" · {next_rank}gacha {rem_pts} ball"

    lines = [
        "📊 Aqlli statistika (birinchi urinishlar)\n",
        f"🏅 Daraja: {rank_line}",
        f"🔥 Seriya: {active_streak} kun (rekord: {best_streak} kun)",
        f"📝 Yechilgan: {tried} | ✅ To'g'ri: {right} ({right * 100 // tried}%)",
        f"🔁 Takrorlashda: {due_n + up_n} ta (bugun: {due_n} ta)",
    ]
    if badges:
        lines.append(f"🎖 Yutuqlar ({len(badges)}/8): " + " · ".join(badges))

    weak, mid, strong = [], [], []
    for r in per_test:
        pct = r["c"] * 100 // r["n"]
        item = f"• {r['title']}: {r['c']}/{r['n']} ({pct}%) {progress_bar(pct)}"
        if pct < 60:
            weak.append(item)
        elif pct < 80:
            mid.append(item)
        else:
            strong.append(item)

    if weak:
        lines.append("\n🔴 Zaif mavzular (<60%):")
        lines.extend(weak)
    if mid:
        lines.append("\n🟡 O'rtacha mavzular (60–79%):")
        lines.extend(mid)
    if strong:
        lines.append("\n🟢 Kuchli mavzular (80%+):")
        lines.extend(strong)

    last = db.execute(
        "SELECT title, correct, total, at FROM results WHERE user_id = ? ORDER BY id DESC LIMIT 5", (user_id,)
    ).fetchall()
    if last:
        lines.append("\n🕒 Oxirgi testlar:")
        for r in last:
            dt = datetime.fromtimestamp(r["at"], UZ_TZ)
            lines.append(f"• {dt:%d.%m} {r['title']} — {r['correct']}/{r['total']}")

    rows = []
    if weak or mid:
        rows.append([("🎯 Zaif mavzulardan mashq (20 ta)", "weak")])
    rows.append(BACK_TO_MENU)
    return "\n".join(lines), kb(rows)


def duel_menu(user_id: int) -> tuple[str, InlineKeyboardMarkup]:
    p = duel_profile(user_id)
    text = (
        "⚔️ Duel — 1vs1\n\n"
        f"{DUEL_QUESTIONS} ta savol, har biriga {DUEL_SECONDS} soniya. Ikkalangizga bir xil savol keladi.\n"
        "Duel ikkalangiz «Tayyorman» ni bosgandan keyingina boshlanadi.\n"
        "Guruh ichida /duel yozib ham guruhdoshlarni duelga chaqirishingiz mumkin.\n\n"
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


def tests_keyboard(page: int, is_admin: bool = False, tests_override: list | None = None) -> InlineKeyboardMarkup:
    tests = tests_override if tests_override is not None else list_tests()
    pages = max(1, (len(tests) + TESTS_PER_PAGE - 1) // TESTS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    chunk = tests[page * TESTS_PER_PAGE:(page + 1) * TESTS_PER_PAGE]
    rows = [[("🔍 Qidirish", "ts")]]
    if is_admin:
        rows.append([("🎲 Guruhga aralash test", "gm")])
    else:
        rows.append([("🎲 Guruhda aralash test", "gp:0")])
    rows += [[(f"{t['title']} ({t['n']})", f"t:{t['id']}")] for t in chunk]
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
    text = f"📚 {test['title']}\n\nSavollar: {test['n']} ta\nHar bir savolga: {PRIVATE_SECONDS} soniya\n\nNechta savol yechasiz?"
    counts = [(str(n), f"go:{test['id']}:{n}") for n in (10, 20, 30) if n < test["n"]]
    rows = [counts] if counts else []
    rows.append([(f"Hammasi ({test['n']})", f"go:{test['id']}:0")])
    if is_admin:
        text += f"\n\n👑 Test ID: {test['id']}"
        rows += [[(f"➡️ {group_titles[gid]}", f"sg:{test['id']}:{i}")] for i, gid in enumerate(GROUP_IDS)]
        rows.append([("📝 Savollar", f"ql:{test['id']}:0"), ("➕ Savol qo'shish", f"qa:{test['id']}")])
        rows.append([("🗑 Testni o'chirish", f"del:{test['id']}")])
    else:
        rows.append([("👥 Guruhda yechish", f"gp:{test['id']}")])
    rows.append([("⬅️ Testlar", "tl:0")])
    return text, kb(rows)


def reminder_view(user_id: int) -> tuple[str, InlineKeyboardMarkup]:
    row = db.execute("SELECT reminder_hour FROM users WHERE id = ?", (user_id,)).fetchone()
    hr = row["reminder_hour"] if row else None
    status = f"✅ Har kuni soat {hr:02d}:00 da (Toshkent vaqti)" if hr is not None else "🔕 Tanlanmagan"
    text = (
        "⏰ Kunlik eslatma\n\n"
        f"Hammaga har kuni {DAILY_REMINDER_HOUR:02d}:00 da eslatma, {DAILY_QUESTION_HOUR:02d}:00 da kun savoli boradi.\n\n"
        f"Qo'shimcha shaxsiy eslatma: {status}\n"
        "Agar belgilangan vaqtgacha test yechmagan bo'lsangiz, bot sizga kunlik mashq va takrorlash eslatmasini yuboradi.\n"
        "Qulay soatni tanlang:"
    )
    hours_row1 = [(f"{h:02d}:00", f"rems:{h}") for h in (7, 14, 18)]
    hours_row2 = [(f"{h:02d}:00", f"rems:{h}") for h in (20, 21, 22)]
    rows = [hours_row1, hours_row2]
    if hr is not None:
        rows.append([("🔕 Eslatmani o'chirish", "remoff")])
    rows.append(BACK_TO_MENU)
    return text, kb(rows)


# ───────────────────────── Dostup ─────────────────────────


async def is_group_member(chat_id: int, user_id: int) -> bool:
    try:
        member = await bot.get_chat_member(chat_id, user_id)
    except TelegramBadRequest:
        return False  # Telegram bu odamni guruhda topa olmadi
    return member.status in MEMBER_STATUSES or (member.status == "restricted" and member.is_member)


async def has_access(user_id: int) -> bool:
    if user_id == ADMIN_ID:
        return True
    status = user_status(user_id)
    if status == "denied":
        return False
    if status == "allowed":
        return True
    for gid in access_group_ids:
        if await is_group_member(gid, user_id):
            return True
    return False


async def gate(user: User, reply) -> bool:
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


# ───────────────────────── Guruh testi (oddiy va aralash) ─────────────────────────


async def stop_or_timeout(event: asyncio.Event, seconds: float):
    """Test to'xtatilguncha yoki vaqt tugaguncha kutadi."""
    waiter = asyncio.create_task(event.wait())
    await asyncio.wait({waiter}, timeout=seconds)
    waiter.cancel()


async def countdown(chat_id: int, total: int, label: str, stop_event: asyncio.Event):
    msg = await bot.send_message(chat_id, countdown_text(total, COUNTDOWN_SECONDS, label))
    for left in range(COUNTDOWN_SECONDS - 1, -1, -1):
        await stop_or_timeout(stop_event, 1)
        if stop_event.is_set():
            return
        await msg.edit_text(countdown_text(total, left, label))
    await stop_or_timeout(stop_event, 1)


async def send_group_quizzes(status: Message, chat_id: int, quizzes: list, label: str = "", starter: User | None = None):
    """Savollar ro'yxatini guruhga bittadan vaqtli quiz qilib yuboradi. Har bir guruhda bir vaqtda bitta test ketadi."""
    if not quizzes:
        await status.answer("Hozircha faol savollar topilmadi.")
        return
    if chat_id in group_runs:
        await status.answer("⏳ Bu guruhda hozir test ketmoqda. Tugashini kuting.")
        return

    stop_event = asyncio.Event()
    # Birinchi await dan oldin band qilinadi: ikki kishi birga bossa ham bitta test boshlanadi
    group_runs[chat_id] = {
        "starter_id": starter.id if starter else ADMIN_ID,
        "stop_event": stop_event,
    }
    scores: dict[int, dict] = {}
    poll_ids = []
    asked = 0
    try:
        if status.chat.id != chat_id:
            minutes = len(quizzes) * (QUESTION_SECONDS + GAP_SECONDS) // 60 + 1
            title_note = f" ({label})" if label else ""
            await status.answer(
                f"✅ {len(quizzes)} ta savol{title_note} «{group_titles.get(chat_id, chat_id)}» guruhiga yuborilmoqda.\n"
                f"Har biri {QUESTION_SECONDS} soniya, taxminan {minutes} daqiqa davom etadi."
            )
        if starter:
            await bot.send_message(
                chat_id, f"👤 Testni {starter.full_name} boshladi.\nTo'xtatish: /stop (boshlagan odam yoki admin)"
            )

        await countdown(chat_id, len(quizzes), label, stop_event)

        for n, q in enumerate(quizzes, start=1):
            if stop_event.is_set():
                break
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
            asked = n
            active_polls[sent.poll.id] = {
                "kind": "group",
                "correct": q["correct"],
                "question_id": q["id"],
                "scores": scores,
                "chat_id": chat_id,
            }
            poll_ids.append(sent.poll.id)
            await stop_or_timeout(stop_event, QUESTION_SECONDS + GAP_SECONDS)
            if stop_event.is_set():
                try:
                    await bot.stop_poll(chat_id, sent.message_id)
                except TelegramBadRequest:
                    pass  # savol vaqti tugab, o'zi yopilib bo'lgan
    finally:
        for pid in poll_ids:
            active_polls.pop(pid, None)
        del group_runs[chat_id]

    if asked == 0:
        await bot.send_message(chat_id, "⏹ Test to'xtatildi.")
        return
    board = leaderboard(scores, asked, label)
    if stop_event.is_set():
        board = "⏹ Test to'xtatildi.\n\n" + board
    for part in split_message(board):
        await bot.send_message(chat_id, part)
    if status.chat.id != chat_id:
        await status.answer(f"🎉 Tayyor! {asked} ta quiz yuborildi.")
        for part in split_message(board):
            await status.answer(part)


async def send_group(status: Message, chat_id: int, test_id: int):
    test = get_test(test_id)
    quizzes = load_questions(test_id)
    await send_group_quizzes(status, chat_id, quizzes, label=test["title"] if test else "")


# Istalgan ishtirokchi guruhda test boshlashi (test_id = 0 — aralash)


def pick_group_questions(test_id: int, count: int) -> tuple[list, str]:
    """(savollar, sarlavha) qaytaradi. count = 0 — testning hamma savoli. Test o'chirilgan bo'lsa savollar bo'sh."""
    if test_id == 0:
        quizzes = load_mixed_questions(min(count, GROUP_MAX_USER_QUESTIONS))
        return quizzes, f"Aralash ({len(quizzes)} ta)"
    test = get_test(test_id)
    if test is None:
        return [], ""
    quizzes = load_questions(test_id)
    random.shuffle(quizzes)
    return (quizzes[:count] if count else quizzes), test["title"]


def group_count_buttons(test_id: int, prefix: str) -> list:
    """Savollar soni tugmalari qatorlari: 10/20/30 va bitta mavzuda «Hammasi»."""
    test = get_test(test_id) if test_id else None
    if test is None:
        return [[(f"{n} ta", f"{prefix}:{n}") for n in (10, 20, 30)]]
    counts = [(f"{n} ta", f"{prefix}:{n}") for n in (10, 20, 30) if n < test["n"]]
    minutes = test["n"] * (QUESTION_SECONDS + GAP_SECONDS) // 60 + 1
    rows = [counts] if counts else []
    rows.append([(f"Hammasi ({test['n']} ta, ~{minutes} daqiqa)", f"{prefix}:0")])
    return rows


def group_tests_keyboard(page: int) -> InlineKeyboardMarkup:
    """Guruh ichidagi /test menyusi."""
    tests = list_tests()
    pages = max(1, (len(tests) + TESTS_PER_PAGE - 1) // TESTS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    rows = [[("🎲 Aralash (barcha testlardan)", "gt:0")]]
    rows += [
        [(f"{t['title']} ({t['n']})", f"gt:{t['id']}")]
        for t in tests[page * TESTS_PER_PAGE:(page + 1) * TESTS_PER_PAGE]
    ]
    nav = []
    if page > 0:
        nav.append(("◀️", f"gtl:{page - 1}"))
    if page < pages - 1:
        nav.append(("▶️", f"gtl:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([("❌ Yopish", "gtx")])
    return kb(rows)


# ───────────────────────── Shaxsiy test ─────────────────────────

FIXED_ORDER_RE = re.compile(
    r"\b[A-D]\s*(?:va|yoki|,)\s*[A-D]\b|javoblar|variantlar|hammasi|yuqoridagi|javob yo'q|barcha javob|hamma javob",
    re.IGNORECASE,
)


def shuffled_options(q: dict) -> tuple[list, int]:
    options = q["options"]
    if any(FIXED_ORDER_RE.search(o) for o in options):
        return options, q["correct"]
    order = list(range(len(options)))
    random.shuffle(order)
    return [options[i] for i in order], order.index(q["correct"])


def report_button(question_id: int) -> InlineKeyboardMarkup:
    return kb([[("⚠️ Savolda xato bor", f"rp:{question_id}")]])


def numbered(question: str, n: int, total: int) -> str:
    prefixed = f"[{n}/{total}] {question}"
    return prefixed if len(prefixed) <= MAX_QUESTION else question


async def run_private(
    user_id: int, title: str, questions: list, is_review: bool = False, track_topics: bool = False
):
    session = sessions[user_id]
    total = len(questions)
    asked = right = missed_in_row = 0
    note = ""
    wrong_items = []
    topic_breakdown: dict[str, list[int]] = {}  # topic -> [correct, total]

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

        waiter = asyncio.create_task(event.wait())
        await asyncio.wait({waiter}, timeout=PRIVATE_SECONDS + 1)
        waiter.cancel()
        active_polls.pop(sent.poll.id, None)
        session["event"], session["poll_id"] = None, None

        if session["stop"]:
            note = "⏹ Test to'xtatildi.\n\n"
            break

        asked += 1
        topic = q.get("topic")
        if track_topics and topic:
            topic_breakdown.setdefault(topic, [0, 0])[1] += 1

        if info["chosen"] is None:
            record_answer(user_id, q["id"], False, is_review=is_review)
            wrong_items.append({
                "q": q["question"],
                "chosen": "⏱ Vaqt tugadi (javob berilmadi)",
                "correct": options[correct],
                "exp": q.get("explanation"),
            })
            missed_in_row += 1
            if missed_in_row == PRIVATE_MAX_MISSED:
                note = f"⏹ Ketma-ket {PRIVATE_MAX_MISSED} ta savol javobsiz qoldi, test to'xtatildi.\n\n"
                break
        else:
            missed_in_row = 0
            ok = info["chosen"] == correct
            record_answer(user_id, q["id"], ok, is_review=is_review)
            if ok:
                right += 1
                if track_topics and topic:
                    topic_breakdown[topic][0] += 1
            else:
                wrong_items.append({
                    "q": q["question"],
                    "chosen": options[info["chosen"]],
                    "correct": options[correct],
                    "exp": q.get("explanation"),
                })
        await asyncio.sleep(PRIVATE_GAP)

    if asked == 0:
        await bot.send_message(user_id, note + MENU_TEXT, reply_markup=MENU)
        return

    with db:
        db.execute(
            "INSERT INTO results (user_id, title, correct, total, at) VALUES (?, ?, ?, ?, ?)",
            (user_id, title, right, asked, int(time.time())),
        )

    last_wrong[user_id] = wrong_items
    summary = [
        f"{note}🏁 {title}\n",
        f"✅ To'g'ri: {right}/{asked} ({right * 100 // asked}%)",
        f"❌ Xato: {asked - right}",
    ]
    if track_topics and topic_breakdown:
        summary.append("\n📚 Mavzular bo'yicha:")
        for t_name, (tc, tn) in sorted(topic_breakdown.items(), key=lambda x: x[1][0] / max(1, x[1][1])):
            summary.append(f"• {t_name}: {tc}/{tn} ({tc * 100 // tn}%)")

    finish_rows = []
    if wrong_items:
        finish_rows.append([(f"📋 Xatolarni ko'rish ({len(wrong_items)} ta)", "wlog")])
    finish_rows.append(BACK_TO_MENU)

    await bot.send_message(user_id, "\n".join(summary), reply_markup=kb(finish_rows))


def private_done(user_id: int, task: asyncio.Task):
    session = sessions.pop(user_id, None)
    if session and session["poll_id"] is not None:
        active_polls.pop(session["poll_id"], None)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Shaxsiy testda xato (user_id=%s, operatsiya: run_private)", user_id, exc_info=task.exception())


def start_private(
    user_id: int, title: str, questions: list, is_review: bool = False, track_topics: bool = False
):
    leave_queue(user_id)
    session = {"stop": False, "event": None, "poll_id": None}
    sessions[user_id] = session
    task = asyncio.create_task(run_private(user_id, title, questions, is_review=is_review, track_topics=track_topics))
    session["task"] = task
    task.add_done_callback(partial(private_done, user_id))


# ───────────────────────── Duel ─────────────────────────


def background_done(task: asyncio.Task):
    background.discard(task)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Fon vazifasida xato", exc_info=task.exception())


def spawn(coro) -> asyncio.Task:
    task = asyncio.create_task(coro)
    background.add(task)
    task.add_done_callback(background_done)
    return task


def leave_queue(user_id: int):
    if queue["user_id"] == user_id:
        queue["task"].cancel()
        queue["user_id"], queue["task"] = None, None


def drop_invites(user_id: int):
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


async def run_duel(a: int, b: int, topic: str, questions: list, group_chat_id: int | None = None):
    players = (a, b)
    names = {uid: duel_profile(uid)["name"] for uid in players}
    total = len(questions)
    intro = (
        f"⚔️ Duel!\n\n{names[a]} 🆚 {names[b]}\n"
        f"Mavzu: {topic}\n{total} ta savol, har biriga {DUEL_SECONDS} soniya.\nTaslim bo'lish: /stop"
    )

    ready = {"left": len(players), "event": asyncio.Event()}
    cards = {}
    for uid in players:
        sessions[uid]["ready"], sessions[uid]["event"] = ready, ready["event"]
        try:
            cards[uid] = await bot.send_message(
                uid,
                f"{intro}\n\n👉 «Tayyorman» ni bosing ({DUEL_READY_SECONDS} soniya ichida). "
                f"Ikkalangiz bosgach, {DUEL_COUNTDOWN} soniyadan keyin boshlanadi.",
                reply_markup=kb([[("✅ Tayyorman", "dy")]]),
            )
        except TelegramForbiddenError:
            if group_chat_id:
                await bot.send_message(
                    group_chat_id,
                    f"⚠️ {names[uid]} botga shaxsiy chatda /start bosmaganligi sababli duel bekor qilindi.",
                )
            for other in players:
                if other in cards:
                    await cards[other].edit_text(f"{intro}\n\n❌ Raqib botga /start bosmagan.")
            return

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

    for left in range(DUEL_COUNTDOWN, 0, -1):
        for uid in players:
            await cards[uid].edit_text(f"{intro}\n\n✅ Ikkalangiz tayyor.\n⏳ Boshlanishiga: {left}")
        await asyncio.sleep(1)
    for uid in players:
        await cards[uid].edit_text(f"{intro}\n\n🚀 Boshladik!")

    right = {a: 0, b: 0}
    spent = {a: 0.0, b: 0.0}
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

        waiter = asyncio.create_task(event.wait())
        await asyncio.wait({waiter}, timeout=DUEL_SECONDS + 1)
        waiter.cancel()
        for uid in players:
            active_polls.pop(infos[uid]["poll_id"], None)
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
    if group_chat_id:
        await bot.send_message(group_chat_id, head)


async def duel_failed(user_id: int):
    await bot.send_message(user_id, "⚠️ Duel texnik sabab bilan to'xtadi, reyting o'zgarmadi.", reply_markup=MENU)


def duel_done(players: tuple, task: asyncio.Task):
    for uid in players:
        session = sessions.pop(uid, None)
        if session and session["poll_id"] is not None:
            active_polls.pop(session["poll_id"], None)
    if not task.cancelled() and task.exception() is not None:
        logging.error("Duelda xato (o'yinchilar: %s, operatsiya: run_duel)", players, exc_info=task.exception())
        for uid in players:
            spawn(duel_failed(uid))


def start_duel(a: int, b: int, topic: str, questions: list, group_chat_id: int | None = None):
    for uid in (a, b):
        leave_queue(uid)
        drop_invites(uid)
        sessions[uid] = {"stop": False, "event": None, "poll_id": None, "ready": None, "is_ready": False}
    task = asyncio.create_task(run_duel(a, b, topic, questions, group_chat_id=group_chat_id))
    for uid in (a, b):
        sessions[uid]["task"] = task
    task.add_done_callback(partial(duel_done, (a, b)))


async def join_duel(message: Message, code: str):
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


# ───────────────────────── Avtomatik kunlik eslatma (09:00) va savol (12:00) ─────────────────────────


def daily_candidates() -> list[int]:
    """Kunlik xabar olishi mumkin bo'lganlar. 'new' holatdagilar (guruh a'zolari) yuborishdan oldin tekshiriladi."""
    rows = db.execute("SELECT id FROM users WHERE status NOT IN ('denied', 'pending') ORDER BY id").fetchall()
    return list(dict.fromkeys([ADMIN_ID] + [r["id"] for r in rows]))


def claim_daily(key: str) -> bool:
    """Xabarni band qiladi. Allaqachon yuborilgan bo'lsa False — bot qayta yonsa ham takror ketmaydi."""
    with db:
        return db.execute(
            "INSERT INTO daily_sent (sent_key) VALUES (?) ON CONFLICT(sent_key) DO NOTHING", (key,)
        ).rowcount > 0


def release_daily(key: str):
    """Vaqtinchalik xatodan keyin bandlikni bekor qiladi — keyingi daqiqada qayta uriniladi."""
    with db:
        db.execute("DELETE FROM daily_sent WHERE sent_key = ?", (key,))


def question_of_the_day(day: str) -> dict | None:
    """Kun savoli: hammaga bitta tasodifiy savol. Oldin kun savoli bo'lganlari imkon qadar takrorlanmaydi."""
    key = f"{day}:question"
    row = db.execute(
        "SELECT q.* FROM daily_sent d JOIN questions q ON q.id = d.question_id "
        "JOIN tests t ON t.id = q.test_id AND t.active = 1 WHERE d.sent_key = ?",
        (key,),
    ).fetchone()
    if row is None:
        row = db.execute(
            "SELECT q.* FROM questions q JOIN tests t ON t.id = q.test_id AND t.active = 1 "
            "WHERE NOT EXISTS (SELECT 1 FROM daily_sent d WHERE d.question_id = q.id) ORDER BY RANDOM() LIMIT 1"
        ).fetchone()
        if row is not None:
            q = question_from_row(row)
        else:
            mixed = load_mixed_questions(1)
            if not mixed:
                return None
            q = mixed[0]
        with db:
            db.execute(
                "INSERT INTO daily_sent (sent_key, question_id) VALUES (?, ?) "
                "ON CONFLICT(sent_key) DO UPDATE SET question_id = excluded.question_id",
                (key, q["id"]),
            )
        return q
    return question_from_row(row)


async def send_daily_reminder(user_id: int):
    due_n, _, _ = review_summary(user_id)
    extra = f"\n🔁 Bugun takrorlash kerak: {due_n} ta savol." if due_n else ""
    await bot.send_message(
        user_id,
        f"☀️ Xayrli tong! Bugungi mashq vaqti bo'ldi.{extra}\n"
        f"🎲 Soat {DAILY_QUESTION_HOUR:02d}:00 da kun savoli keladi.\n\nBo'limni tanlang:",
        reply_markup=kb([
            [("🎯 Imtihon (30 ta)", "exam"), ("🔁 Xatolarim", "err")],
            [("📚 Testlar", "tl:0")],
        ]),
    )


async def send_daily_question(user_id: int, q: dict):
    """Kun savoli active_polls ga yozilmaydi, shuning uchun javobi reytingga ta'sir qilmaydi."""
    options, correct = shuffled_options(q)
    prefixed = f"🎲 Kun savoli: {q['question']}"
    await bot.send_poll(
        chat_id=user_id,
        question=prefixed if len(prefixed) <= MAX_QUESTION else q["question"],
        options=options,
        type="quiz",
        correct_option_id=correct,
        explanation=q["explanation"],
        reply_markup=report_button(q["id"]),
    )


async def daily_broadcast(day: str, kind: str, send):
    """`send(user_id)` ni ruxsati bor har bir odamga kuniga bir marta bajaradi."""
    sent = 0
    for uid in daily_candidates():
        if uid in sessions:
            continue  # test yechayotgan odamga xalaqit bermaymiz, keyingi daqiqada yuboriladi
        key = f"{day}:{kind}:u:{uid}"
        if not claim_daily(key):
            continue
        try:
            if not await has_access(uid):
                continue
            await send(uid)
            sent += 1
        except TelegramRetryAfter as e:
            release_daily(key)
            logging.warning("Kunlik xabar: Telegram %s soniya kutishni so'radi", e.retry_after)
            await asyncio.sleep(e.retry_after)
        except (TelegramForbiddenError, TelegramBadRequest) as e:
            # Botni bloklagan yoki /start bosmagan — bugun qayta urinilmaydi
            logging.info("Kunlik xabar yetmadi (user_id=%s): %s", uid, e)
        except Exception:
            release_daily(key)
            logging.exception("Kunlik xabarda xato (user_id=%s)", uid)
        await asyncio.sleep(DAILY_SEND_PAUSE)
    if sent:
        logging.info("Kunlik xabar (%s, %s): %s kishiga yuborildi", kind, day, sent)


async def daily_tick(now: datetime):
    """Vaqti kelgan kunlik xabarlarni yuboradi. Bot kechroq yonsa, DAILY_GRACE_HOURS ichida baribir yuboradi."""
    day = now.strftime("%Y-%m-%d")
    if DAILY_REMINDER_HOUR <= now.hour < DAILY_REMINDER_HOUR + DAILY_GRACE_HOURS:
        with db:
            db.execute("DELETE FROM daily_sent WHERE sent_key LIKE ? AND sent_key < ?", ("%:u:%", day))
        await daily_broadcast(day, "reminder", send_daily_reminder)
    if DAILY_QUESTION_HOUR <= now.hour < DAILY_QUESTION_HOUR + DAILY_GRACE_HOURS:
        q = question_of_the_day(day)
        if q is not None:
            await daily_broadcast(day, "question", partial(send_daily_question, q=q))


async def daily_loop():
    while True:
        try:
            await daily_tick(uz_now())
        except Exception:
            logging.exception("Kunlik tarqatish siklida xato")
        await asyncio.sleep(30)


# ───────────────────────── Shaxsiy eslatma (foydalanuvchi tanlagan soatda) ─────────────────────────


async def reminder_loop():
    """Har daqiqada Toshkent soatini tekshirib, eslatma yoqilgan foydalanuvchilarga xabar yuboradi."""
    while True:
        try:
            await asyncio.sleep(60)
            now = uz_now()
            if now.hour == DAILY_REMINDER_HOUR:
                continue  # bu soatda umumiy eslatma ketadi, ikkita xabar bormasin
            today = now.strftime("%Y-%m-%d")
            day_start = uz_today_start_ts()
            rows = db.execute(
                "SELECT id FROM users WHERE reminder_hour = ? AND (last_reminded_day IS NULL OR last_reminded_day != ?)",
                (now.hour, today),
            ).fetchall()
            for r in rows:
                uid = r["id"]
                if uid in sessions:
                    continue
                solved_today = db.execute(
                    "SELECT 1 FROM answers WHERE user_id = ? AND at >= ? LIMIT 1", (uid, day_start)
                ).fetchone()
                with db:
                    db.execute("UPDATE users SET last_reminded_day = ? WHERE id = ?", (today, uid))
                if solved_today:
                    continue
                due_n, _, _ = review_summary(uid)
                extra = f"\n🔁 Bugungi takrorlash: {due_n} ta savol." if due_n else ""
                try:
                    await bot.send_message(
                        uid,
                        f"⏰ Kunlik mashq vaqti bo'ldi!{extra}\n\nBilimlarni mustahkamlash uchun bo'limni tanlang:",
                        reply_markup=kb([
                            [("🎯 Imtihon (30 ta)", "exam"), ("🔁 Xatolarim", "err")],
                            [("📚 Testlar", "tl:0")],
                        ]),
                    )
                except TelegramForbiddenError:
                    with db:
                        db.execute("UPDATE users SET reminder_hour = NULL WHERE id = ?", (uid,))
        except Exception:
            logging.exception("Eslatma siklida xato")


# ───────────────────────── Admin: testlar, tahrirlash va hisobot ─────────────────────────

PRIVATE = F.chat.type == "private"
GROUP_CHAT = F.chat.type.in_({"group", "supergroup"})
PRIVATE_ADMIN = PRIVATE & (F.from_user.id == ADMIN_ID)
IS_ADMIN = F.from_user.id == ADMIN_ID


async def receive_tests(message: Message, text: str, title: str):
    quizzes, errors = parse_quizzes(text)

    if errors:
        await message.answer("❌ Xatolar topildi, hech narsa saqlanmadi:\n\n" + "\n".join(errors[:40]))
        return
    if not quizzes:
        await message.answer("Test topilmadi.\n\n" + FORMAT_HELP)
        return

    test_id, replaced = save_test(title, quizzes)
    rows = [[(f"➡️ {group_titles[gid]}", f"sg:{test_id}:{i}")] for i, gid in enumerate(GROUP_IDS)]
    rows.append([("📝 Savollar", f"ql:{test_id}:0"), ("➕ Savol qo'shish", f"qa:{test_id}")])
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


def can_start_in_group(chat_id: int, user_id: int) -> bool:
    """Admin istalgan guruhda, boshqalar faqat ulangan guruhlarda test boshlaydi. Bloklanganlar boshlay olmaydi."""
    if user_id == ADMIN_ID:
        return True
    return chat_id in GROUP_IDS and user_status(user_id) != "denied"


@dp.message(Command("aralash"), GROUP_CHAT)
async def cmd_group_mixed(message: Message, command: CommandObject):
    """Guruh ichida /aralash yoki /aralash 25 buyrug'i bilan aralash test boshlaydi."""
    user = message.from_user
    if user is None or not can_start_in_group(message.chat.id, user.id):
        return
    arg = (command.args or "").strip()
    limit = 100 if user.id == ADMIN_ID else GROUP_MAX_USER_QUESTIONS
    count = min(max(int(arg), 5), limit) if arg.isdecimal() else GROUP_MIXED_DEFAULT
    quizzes = load_mixed_questions(count)
    await send_group_quizzes(
        message, message.chat.id, quizzes, label=f"Aralash ({len(quizzes)} ta)", starter=user
    )


@dp.message(Command("test"), GROUP_CHAT)
async def cmd_group_test(message: Message):
    """Guruhda istalgan ishtirokchi mavzu tanlab test boshlaydi."""
    user = message.from_user
    if user is None or not can_start_in_group(message.chat.id, user.id):
        return
    if message.chat.id in group_runs:
        await message.reply("⏳ Hozir test ketmoqda. Tugashini kuting.")
        return
    if not list_tests():
        await message.reply("Hozircha testlar yo'q.")
        return
    await message.answer("📚 Guruhda yechish uchun testni tanlang:", reply_markup=group_tests_keyboard(0))


async def is_group_admin(message: Message) -> bool:
    """Bot admini, guruh admini yoki guruh nomidan (anonim) yozgan admin."""
    if message.sender_chat is not None:
        return message.sender_chat.id == message.chat.id
    if message.from_user.id == ADMIN_ID:
        return True
    member = await bot.get_chat_member(message.chat.id, message.from_user.id)
    return member.status in ("creator", "administrator")


def remember_member(chat_id: int, user: User):
    """Guruhda ko'ringan odamni /hamma uchun eslab qoladi. Telegram botga a'zolar ro'yxatini bermaydi."""
    if user.is_bot or seen_members.get((chat_id, user.id)) == user.full_name:
        return
    with db:
        db.execute(
            "INSERT INTO group_members (chat_id, user_id, name) VALUES (?, ?, ?) "
            "ON CONFLICT(chat_id, user_id) DO UPDATE SET name = excluded.name",
            (chat_id, user.id, user.full_name),
        )
    seen_members[(chat_id, user.id)] = user.full_name


def forget_member(chat_id: int, user_id: int):
    seen_members.pop((chat_id, user_id), None)
    with db:
        db.execute("DELETE FROM group_members WHERE chat_id = ? AND user_id = ?", (chat_id, user_id))


@dp.message.outer_middleware()
async def track_members(handler, message: Message, data: dict):
    """Ulangan guruhlarda yozgan, qo'shilgan va chiqqan odamlarni kuzatadi."""
    if message.chat.id in GROUP_IDS:
        if message.left_chat_member:
            forget_member(message.chat.id, message.left_chat_member.id)
        else:
            joined = message.new_chat_members or []
            for user in [*joined, message.from_user]:
                if user is not None:
                    remember_member(message.chat.id, user)
    return await handler(message, data)


async def retry_after(call):
    """`call()` ni bajaradi; Telegram kutishni so'rasa, kutib qayta uradi."""
    while True:
        try:
            return await call()
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after)


async def known_members(chat_id: int) -> list[tuple[int, str]]:
    """Bot biladigan va hozir ham guruhda bo'lgan odamlar: [(id, ism)]."""
    names = {r["id"]: r["name"] for r in db.execute("SELECT id, name FROM users").fetchall()}
    rows = db.execute("SELECT user_id, name FROM group_members WHERE chat_id = ?", (chat_id,)).fetchall()
    names.update({r["user_id"]: r["name"] for r in rows})
    limit = asyncio.Semaphore(10)

    async def check(user_id: int) -> bool:
        async with limit:
            return await retry_after(lambda: is_group_member(chat_id, user_id))

    present = await asyncio.gather(*(check(uid) for uid in names))
    return [item for item, ok in zip(names.items(), present) if ok]


@dp.message(Command("hamma"), GROUP_CHAT)
async def cmd_tag_all(message: Message, command: CommandObject):
    """/hamma [matn] — guruhdagi odamlarni belgilab chaqiradi."""
    chat_id = message.chat.id
    if message.from_user is None or not can_start_in_group(chat_id, message.from_user.id):
        return
    if not await is_group_admin(message):
        await message.reply("Hammani faqat guruh adminlari belgilay oladi.")
        return
    if chat_id in tagging:
        await message.reply("⏳ Hammani belgilash allaqachon ketmoqda.")
        return
    tagging.add(chat_id)
    try:
        people = [(uid, name) for uid, name in await known_members(chat_id) if uid != message.from_user.id]
        if not people:
            await message.reply("Hozircha hech kimni bilmayman. Guruhda yozgan yoki test yechganlar eslab qolinadi.")
            return
        head = html.escape((command.args or "").strip()[:500] or "Test boshlanmoqda, hammani kutamiz!")
        for i in range(0, len(people), MENTIONS_PER_MESSAGE):
            if i:
                await asyncio.sleep(MENTION_PAUSE)
            links = ", ".join(
                f'<a href="tg://user?id={uid}">{html.escape(name)}</a>'
                for uid, name in people[i:i + MENTIONS_PER_MESSAGE]
            )
            text = f"📢 {head}\n\n{links}"
            await retry_after(lambda: bot.send_message(chat_id, text, parse_mode="HTML"))
    finally:
        tagging.discard(chat_id)


@dp.message(Command("stop"), GROUP_CHAT)
async def cmd_group_stop(message: Message):
    """Guruh testini boshlagan odam, bot admini yoki guruh admini to'xtatadi."""
    run = group_runs.get(message.chat.id)
    if run is None or message.from_user is None:
        return
    if message.from_user.id != run["starter_id"] and not await is_group_admin(message):
        await message.reply("Testni faqat boshlagan odam yoki admin to'xtata oladi.")
        return
    run["stop_event"].set()


async def group_callback_ok(callback: CallbackQuery) -> bool:
    if can_start_in_group(callback.message.chat.id, callback.from_user.id):
        return True
    await callback.answer("Sizga ruxsat berilmagan.", show_alert=True)
    return False


@dp.callback_query(F.data.regexp(r"^gtl:\d+$"))
async def cb_group_tests(callback: CallbackQuery):
    if not await group_callback_ok(callback):
        return
    await callback.answer()
    page = int(callback.data.split(":")[1])
    await callback.message.edit_text(
        "📚 Guruhda yechish uchun testni tanlang:", reply_markup=group_tests_keyboard(page)
    )


@dp.callback_query(F.data == "gtx")
async def cb_group_tests_close(callback: CallbackQuery):
    await callback.answer()
    await callback.message.edit_text("❌ Yopildi. Test boshlash: /test")


@dp.callback_query(F.data.regexp(r"^gt:\d+$"))
async def cb_group_test_count(callback: CallbackQuery):
    if not await group_callback_ok(callback):
        return
    test_id = int(callback.data.split(":")[1])
    test = get_test(test_id) if test_id else None
    if test_id and test is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    title = test["title"] if test else "Aralash"
    await callback.message.edit_text(
        f"📚 {title}\n\nNechta savol yechamiz?",
        reply_markup=kb(group_count_buttons(test_id, f"gs:{test_id}") + [[("⬅️ Testlar", "gtl:0")]]),
    )


@dp.callback_query(F.data.regexp(r"^gs:\d+:\d+$"))
async def cb_group_test_start(callback: CallbackQuery):
    if not await group_callback_ok(callback):
        return
    chat_id = callback.message.chat.id
    if chat_id in group_runs:
        await callback.answer("Hozir test ketmoqda. Tugashini kuting.", show_alert=True)
        return
    _, test_id, count = callback.data.split(":")
    quizzes, label = pick_group_questions(int(test_id), int(count))
    if not quizzes:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(f"▶️ {label} — {len(quizzes)} ta savol")
    await send_group_quizzes(callback.message, chat_id, quizzes, label=label, starter=callback.from_user)


@dp.callback_query(F.data.regexp(r"^gp:\d+$"))
async def cb_pick_group(callback: CallbackQuery):
    """Shaxsiy chatdan guruhda test boshlash: odam a'zo bo'lgan guruhlar ko'rsatiladi."""
    if not await callback_gate(callback):
        return
    test_id = int(callback.data.split(":")[1])
    if test_id and get_test(test_id) is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    rows = []
    for i, gid in enumerate(GROUP_IDS):
        if await is_group_member(gid, callback.from_user.id):
            rows.append([(f"👥 {group_titles[gid]}", f"gpg:{test_id}:{i}")])
    if not rows:
        await callback.answer("Siz ulangan guruhlarning birortasida ham a'zo emassiz.", show_alert=True)
        return
    await callback.answer()
    rows.append([("⬅️ Orqaga", f"t:{test_id}" if test_id else "tl:0")])
    await callback.message.edit_text("👥 Qaysi guruhda yechamiz?", reply_markup=kb(rows))


@dp.callback_query(F.data.regexp(r"^gpg:\d+:\d+$"))
async def cb_pick_group_count(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    _, test_id, idx = callback.data.split(":")
    if int(test_id) and get_test(int(test_id)) is None:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(
        f"👥 {group_titles[GROUP_IDS[int(idx)]]}\n\nNechta savol yuborilsin?",
        reply_markup=kb(
            group_count_buttons(int(test_id), f"gps:{test_id}:{idx}") + [[("⬅️ Orqaga", f"gp:{test_id}")]]
        ),
    )


@dp.callback_query(F.data.regexp(r"^gps:\d+:\d+:\d+$"))
async def cb_start_in_group(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    _, test_id, idx, count = callback.data.split(":")
    gid = GROUP_IDS[int(idx)]
    if not await is_group_member(gid, callback.from_user.id):
        await callback.answer("Siz bu guruhda a'zo emassiz.", show_alert=True)
        return
    if gid in group_runs:
        await callback.answer("Bu guruhda hozir test ketmoqda. Tugashini kuting.", show_alert=True)
        return
    quizzes, label = pick_group_questions(int(test_id), int(count))
    if not quizzes:
        await callback.answer("Bu test o'chirilgan.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(f"▶️ {label} — «{group_titles[gid]}»", reply_markup=kb([BACK_TO_MENU]))
    await send_group_quizzes(callback.message, gid, quizzes, label=label, starter=callback.from_user)


@dp.message(Command("sinov"), PRIVATE_ADMIN)
async def cmd_daily_preview(message: Message):
    """09:00 eslatma va 12:00 kun savolini faqat adminning o'ziga ko'rsatadi."""
    await send_daily_reminder(ADMIN_ID)
    sample = load_mixed_questions(1)
    if not sample:
        await message.answer("Hozircha faol savollar topilmadi.")
        return
    await send_daily_question(ADMIN_ID, sample[0])


@dp.message(Command("duel"), GROUP_CHAT)
async def cmd_group_duel(message: Message):
    """Guruh ichida /duel buyrug'i bilan tezkor duel chaqiruvi yaratadi."""
    user = message.from_user
    if user is None:
        return
    upsert_user(user)
    if not await has_access(user.id):
        return
    if user.id in sessions:
        await message.reply("Avval joriy testingizni tugating yoki /stop yuboring.")
        return
    if not list_tests():
        await message.reply("Hozircha faol testlar yo'q.")
        return

    # Eski chaqiruvlarini tozalaymiz
    for c in [k for k, v in group_duels.items() if v["host"] == user.id]:
        del group_duels[c]

    code = secrets.token_urlsafe(6)
    group_duels[code] = {"host": user.id, "host_name": user.full_name, "chat_id": message.chat.id}
    await message.answer(
        f"⚔️ {user.full_name} 1vs1 duelga chaqirmoqda!\n"
        f"📋 {DUEL_QUESTIONS} ta aralash savol · ⏱ {DUEL_SECONDS} soniyadan\n\n"
        "Kim birinchi «Qabul qilish» ni bossa, duel boshlanadi!",
        reply_markup=kb([
            [("⚔️ Qabul qilish", f"gd:{code}")],
            [("❌ Bekor qilish", f"gdx:{code}")],
        ]),
    )


@dp.callback_query(F.data.regexp(r"^gd:[\w-]+$"))
async def cb_group_duel_accept(callback: CallbackQuery):
    code = callback.data.split(":", 1)[1]
    challenge = group_duels.get(code)
    if challenge is None:
        await callback.answer("Bu duel chaqiruvi allaqachon qabul qilingan yoki bekor qilingan.", show_alert=True)
        return
    guest = callback.from_user
    upsert_user(guest)
    if guest.id == challenge["host"]:
        await callback.answer("O'zingizning chaqiruvingizni qabul qila olmaysiz.", show_alert=True)
        return
    if not await has_access(guest.id):
        await callback.answer("Sizga botdan foydalanishga ruxsat berilmagan.", show_alert=True)
        return
    if guest.id in sessions:
        await callback.answer("Avval joriy testingizni tugating yoki /stop yuboring.", show_alert=True)
        return
    if challenge["host"] in sessions:
        await callback.answer("Chaqiruvchi hozir boshqa test yechmoqda.", show_alert=True)
        return

    questions = duel_questions(0)
    if not questions:
        await callback.answer("Savollar topilmadi.", show_alert=True)
        return

    del group_duels[code]
    await callback.answer("Duel boshlandi!")
    await callback.message.edit_text(
        f"⚔️ Duel boshlandi: {challenge['host_name']} 🆚 {guest.full_name}!\n"
        "Savollar shaxsiy chatga yuborildi."
    )
    start_duel(
        challenge["host"],
        guest.id,
        "Aralash (Guruh dueli)",
        questions,
        group_chat_id=challenge["chat_id"],
    )


@dp.callback_query(F.data.regexp(r"^gdx:[\w-]+$"))
async def cb_group_duel_cancel(callback: CallbackQuery):
    code = callback.data.split(":", 1)[1]
    challenge = group_duels.get(code)
    if challenge is None:
        await callback.answer("Allaqachon yakunlangan.")
        return
    if callback.from_user.id not in (challenge["host"], ADMIN_ID):
        await callback.answer("Faqat chaqirgan odam bekor qila oladi.", show_alert=True)
        return
    del group_duels[code]
    await callback.answer("Bekor qilindi")
    await callback.message.edit_text(f"❌ {challenge['host_name']} duel chaqiruvini bekor qildi.")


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


@dp.message(Command("hisobot"), PRIVATE_ADMIN)
async def cmd_report(message: Message):
    """Oxirgi 7 kunlik o'quvchilar faolligi hisoboti."""
    week_ago = int(time.time()) - 7 * 86400
    active_rows = db.execute(
        "SELECT u.id, u.name, COUNT(*) AS total, SUM(a.correct) AS right_n "
        "FROM answers a JOIN users u ON u.id = a.user_id "
        "WHERE a.at >= ? GROUP BY u.id, u.name ORDER BY total DESC, right_n DESC",
        (week_ago,),
    ).fetchall()
    active_ids = {r["id"] for r in active_rows}
    inactive_rows = db.execute(
        "SELECT id, name FROM users WHERE status = 'allowed' ORDER BY name"
    ).fetchall()
    inactive = [r for r in inactive_rows if r["id"] not in active_ids and r["id"] != ADMIN_ID]

    total_ans = sum(r["total"] for r in active_rows)
    lines = [
        "📊 7 kunlik faollik hisoboti\n",
        f"👥 Faol o'quvchilar: {len(active_rows)} nafar",
        f"📝 Jami yechilgan savollar: {total_ans} ta\n",
    ]
    if active_rows:
        lines.append("🔥 Eng faollar:")
        for i, r in enumerate(active_rows[:25], start=1):
            pct = r["right_n"] * 100 // max(1, r["total"])
            lines.append(f"{i}. {r['name']} — {r['total']} ta ({pct}% to'g'ri)")
    if inactive:
        lines.append(f"\n😴 Oxirgi 7 kunda umuman test yechmaganlar ({len(inactive)}):")
        for r in inactive[:30]:
            lines.append(f"• {r['name']} (ID {r['id']})")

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
    if not db.is_pg:
        return DB_PATH
    snap_path = os.path.join(tempfile.gettempdir(), "quiz_backup.db")
    if os.path.exists(snap_path):
        os.remove(snap_path)
    snap = sqlite3.connect(snap_path)
    snap.executescript(SCHEMA_SQLITE)
    tables = (
        (
            "users",
            (
                "id", "name", "username", "status", "joined",
                "duel_rating", "duel_wins", "duel_losses", "duel_draws",
                "streak_days", "best_streak", "last_active_day", "reminder_hour", "last_reminded_day",
            ),
        ),
        ("tests", ("id", "title", "active", "created")),
        ("questions", ("id", "test_id", "question", "options", "correct", "explanation")),
        ("answers", ("id", "user_id", "question_id", "correct", "at")),
        ("results", ("id", "user_id", "title", "correct", "total", "at")),
        ("reports", ("user_id", "question_id", "at")),
        ("duels", ("id", "a_id", "b_id", "a_score", "b_score", "winner_id", "at")),
        ("spaced_reviews", ("user_id", "question_id", "stage", "due_at")),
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
    src_db = sqlite3.connect(sqlite_file)
    src_db.row_factory = sqlite3.Row
    src_cols = {r["name"] for r in src_db.execute("PRAGMA table_info(users)")}
    src_tables = {r["name"] for r in src_db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    with db:
        for r in src_db.execute("SELECT * FROM users"):
            db.execute(
                "INSERT INTO users (id, name, username, status, joined, duel_rating, duel_wins, duel_losses, duel_draws, "
                "streak_days, best_streak, last_active_day, reminder_hour, last_reminded_day) "
                "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT(id) DO UPDATE SET "
                "name = excluded.name, username = excluded.username, status = excluded.status, "
                "duel_rating = excluded.duel_rating, duel_wins = excluded.duel_wins, "
                "duel_losses = excluded.duel_losses, duel_draws = excluded.duel_draws",
                (
                    r["id"], r["name"], r["username"], r["status"], r["joined"],
                    r["duel_rating"] if "duel_rating" in src_cols else ELO_START,
                    r["duel_wins"] if "duel_wins" in src_cols else 0,
                    r["duel_losses"] if "duel_losses" in src_cols else 0,
                    r["duel_draws"] if "duel_draws" in src_cols else 0,
                    r["streak_days"] if "streak_days" in src_cols else 0,
                    r["best_streak"] if "best_streak" in src_cols else 0,
                    r["last_active_day"] if "last_active_day" in src_cols else None,
                    r["reminder_hour"] if "reminder_hour" in src_cols else None,
                    r["last_reminded_day"] if "last_reminded_day" in src_cols else None,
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
        if "spaced_reviews" in src_tables:
            sr_rows = src_db.execute("SELECT user_id, question_id, stage, due_at FROM spaced_reviews").fetchall()
            if sr_rows:
                db.executemany(
                    "INSERT INTO spaced_reviews (user_id, question_id, stage, due_at) VALUES (?, ?, ?, ?) "
                    "ON CONFLICT(user_id, question_id) DO NOTHING",
                    [(r["user_id"], r["question_id"], r["stage"], r["due_at"]) for r in sr_rows],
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
    await message.answer_document(FSInputFile(path), caption=f"Baza nusxasi — {uz_now():%d.%m.%Y %H:%M}")


@dp.callback_query(F.data == "gm", IS_ADMIN)
async def cb_group_mixed_count(callback: CallbackQuery):
    if not list_tests():
        await callback.answer("Hozircha testlar yo'q.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(
        "🎲 Guruhga aralash test yuborish\n\nNechta savol yuborilsin?",
        reply_markup=kb([
            [("15 ta", "gm_n:15"), ("25 ta", "gm_n:25")],
            [("30 ta", "gm_n:30"), ("50 ta", "gm_n:50")],
            [("⬅️ Testlar", "tl:0")],
        ]),
    )


@dp.callback_query(F.data.regexp(r"^gm_n:\d+$"), IS_ADMIN)
async def cb_group_mixed_target(callback: CallbackQuery):
    count = int(callback.data.split(":")[1])
    await callback.answer()
    rows = [[(f"➡️ {group_titles[gid]}", f"gm_g:{count}:{i}")] for i, gid in enumerate(GROUP_IDS)]
    rows.append([("⬅️ Orqaga", "gm")])
    await callback.message.edit_text(
        f"🎲 {count} ta aralash savolni qaysi guruhga yuboramiz?",
        reply_markup=kb(rows),
    )


@dp.callback_query(F.data.regexp(r"^gm_g:\d+:\d+$"), IS_ADMIN)
async def cb_group_mixed_send(callback: CallbackQuery):
    _, count_s, idx_s = callback.data.split(":")
    count = int(count_s)
    gid = GROUP_IDS[int(idx_s)]
    await callback.answer()
    quizzes = load_mixed_questions(count)
    await send_group_quizzes(callback.message, gid, quizzes, label=f"Aralash ({len(quizzes)} ta)")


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


@dp.callback_query(F.data.regexp(r"^ql:\d+:\d+$"), IS_ADMIN)
async def cb_question_list(callback: CallbackQuery):
    _, tid_s, page_s = callback.data.split(":")
    test_id, page = int(tid_s), int(page_s)
    test = get_test(test_id)
    if test is None:
        await callback.answer("Test topilmadi.", show_alert=True)
        return
    questions = load_questions(test_id)
    pages = max(1, (len(questions) + QUESTIONS_PER_PAGE - 1) // QUESTIONS_PER_PAGE)
    page = min(max(page, 0), pages - 1)
    start = page * QUESTIONS_PER_PAGE
    chunk = questions[start:start + QUESTIONS_PER_PAGE]
    rows = [
        [(f"{start + i + 1}. {q['question'][:36]}", f"qv:{q['id']}")]
        for i, q in enumerate(chunk)
    ]
    nav = []
    if page > 0:
        nav.append(("◀️", f"ql:{test_id}:{page - 1}"))
    if page < pages - 1:
        nav.append(("▶️", f"ql:{test_id}:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([("➕ Savol qo'shish", f"qa:{test_id}")])
    rows.append([("⬅️ Test", f"t:{test_id}")])
    await callback.answer()
    await callback.message.edit_text(
        f"📝 «{test['title']}» savollari ({len(questions)} ta):",
        reply_markup=kb(rows),
    )


@dp.callback_query(F.data.regexp(r"^qv:\d+$"), IS_ADMIN)
async def cb_question_view(callback: CallbackQuery):
    qid = int(callback.data.split(":")[1])
    row = db.execute("SELECT * FROM questions WHERE id = ?", (qid,)).fetchone()
    if row is None:
        await callback.answer("Savol topilmadi.", show_alert=True)
        return
    q = question_from_row(row)
    lines = [f"🆔 Savol #{q['id']}\n", q["question"]]
    lines += [f"{'✅' if i == q['correct'] else '▫️'} {chr(65 + i)}) {o}" for i, o in enumerate(q["options"])]
    if q["explanation"]:
        lines.append(f"\n💡 Izoh: {q['explanation']}")
    await callback.answer()
    await callback.message.edit_text(
        "\n".join(lines),
        reply_markup=kb([
            [("✏️ Tahrirlash", f"qe:{q['id']}"), ("🗑 O'chirish", f"qd:{q['id']}")],
            [("⬅️ Savollar", f"ql:{q['test_id']}:0")],
        ]),
    )


@dp.callback_query(F.data.regexp(r"^qe:\d+$"), IS_ADMIN)
async def cb_question_edit_start(callback: CallbackQuery):
    qid = int(callback.data.split(":")[1])
    row = db.execute("SELECT * FROM questions WHERE id = ?", (qid,)).fetchone()
    if row is None:
        await callback.answer("Savol topilmadi.", show_alert=True)
        return
    q = question_from_row(row)
    admin_state[ADMIN_ID] = {"mode": "edit", "question_id": qid, "test_id": q["test_id"]}
    await callback.answer()
    await callback.message.answer(
        f"✏️ Savol #{qid} ni tahrirlash.\n\n"
        "Quyidagi matndan nusxa olib, o'zgartirilgan holda yuboring:\n\n"
        f"{format_question_block(q)}",
        reply_markup=kb([[("❌ Bekor qilish", "qcancel")]]),
    )


@dp.callback_query(F.data.regexp(r"^qa:\d+$"), IS_ADMIN)
async def cb_question_add_start(callback: CallbackQuery):
    tid = int(callback.data.split(":")[1])
    test = get_test(tid)
    if test is None:
        await callback.answer("Test topilmadi.", show_alert=True)
        return
    admin_state[ADMIN_ID] = {"mode": "add", "test_id": tid}
    await callback.answer()
    await callback.message.answer(
        f"➕ «{test['title']}» testiga yangi savol qo'shish.\n\n"
        "Savolni shu ko'rinishda yuboring:\n\n"
        "Savol matni?\nA) variant\n*B) to'g'ri variant\nC) variant\nIzoh: ixtiyoriy izoh",
        reply_markup=kb([[("❌ Bekor qilish", "qcancel")]]),
    )


@dp.callback_query(F.data.regexp(r"^qd:\d+$"), IS_ADMIN)
async def cb_question_delete(callback: CallbackQuery):
    qid = int(callback.data.split(":")[1])
    row = db.execute("SELECT test_id FROM questions WHERE id = ?", (qid,)).fetchone()
    if row is None:
        await callback.answer("Savol allaqachon o'chirilgan.", show_alert=True)
        return
    tid = row["test_id"]
    with db:
        db.execute("DELETE FROM questions WHERE id = ?", (qid,))
        db.execute("DELETE FROM spaced_reviews WHERE question_id = ?", (qid,))
    await callback.answer("Savol o'chirildi!")
    await callback.message.edit_text(
        f"🗑 Savol #{qid} o'chirildi.",
        reply_markup=kb([[("⬅️ Savollar", f"ql:{tid}:0")], BACK_TO_MENU]),
    )


@dp.callback_query(F.data == "qcancel", IS_ADMIN)
async def cb_question_cancel(callback: CallbackQuery):
    admin_state.pop(ADMIN_ID, None)
    await callback.answer("Bekor qilindi")
    await callback.message.edit_text("❌ Bekor qilindi.", reply_markup=kb([BACK_TO_MENU]))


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
async def handle_admin_text(message: Message):
    # 1. Agar admin savol qo'shish/tahrirlash rejimida bo'lsa
    state = admin_state.get(ADMIN_ID)
    if state is not None:
        quizzes, errors = parse_quizzes(message.text)
        if errors:
            await message.answer("❌ Xato topildi:\n" + "\n".join(errors) + "\n\nQaytadan yuboring yoki bekor qiling:")
            return
        if len(quizzes) != 1:
            await message.answer("Faqat 1 ta savol blokini yuboring.")
            return
        q = quizzes[0]
        opts_json = json.dumps(q["options"], ensure_ascii=False)
        if state["mode"] == "edit":
            qid = state["question_id"]
            with db:
                db.execute(
                    "UPDATE questions SET question = ?, options = ?, correct = ?, explanation = ? WHERE id = ?",
                    (q["question"], opts_json, q["correct"], q["explanation"], qid),
                )
            admin_state.pop(ADMIN_ID, None)
            await message.answer(
                f"✅ Savol #{qid} yangilandi!",
                reply_markup=kb([[("👁 Ko'rish", f"qv:{qid}"), ("⬅️ Savollar", f"ql:{state['test_id']}:0")]]),
            )
            return
        if state["mode"] == "add":
            tid = state["test_id"]
            with db:
                new_id = db.execute(
                    "INSERT INTO questions (test_id, question, options, correct, explanation) VALUES (?, ?, ?, ?, ?) RETURNING id",
                    (tid, q["question"], opts_json, q["correct"], q["explanation"]),
                ).fetchone()["id"]
            admin_state.pop(ADMIN_ID, None)
            await message.answer(
                f"✅ Yangi savol qo'shildi (ID #{new_id})!",
                reply_markup=kb([
                    [("➕ Yana qo'shish", f"qa:{tid}"), ("⬅️ Savollar", f"ql:{tid}:0")],
                ]),
            )
            return

    # 2. Agar admin test qidirayotgan bo'lsa
    if ADMIN_ID in search_wait:
        search_wait.discard(ADMIN_ID)
        found = list_tests(message.text)
        if not found:
            await message.answer(f"«{message.text}» bo'yicha test topilmadi.", reply_markup=kb([[("⬅️ Testlar", "tl:0")]]))
            return
        await message.answer(
            f"🔍 «{message.text}» bo'yicha topilgan testlar ({len(found)} ta):",
            reply_markup=tests_keyboard(0, is_admin=True, tests_override=found),
        )
        return

    # 3. Oddiy matn yuborilsa — yangi test sifatida saqlanadi
    await receive_tests(message, message.text, f"Test {uz_now():%d.%m %H:%M}")


@dp.message(PRIVATE)
async def handle_other(message: Message):
    if not await gate(message.from_user, message.answer):
        return
    uid = message.from_user.id
    if uid in search_wait and message.text and not message.text.startswith("/"):
        search_wait.discard(uid)
        found = list_tests(message.text)
        if not found:
            await message.answer(f"«{message.text}» bo'yicha test topilmadi.", reply_markup=kb([[("⬅️ Testlar", "tl:0")]]))
            return
        await message.answer(
            f"🔍 «{message.text}» bo'yicha topilgan testlar ({len(found)} ta):",
            reply_markup=tests_keyboard(0, is_admin=False, tests_override=found),
        )
        return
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
    if await gate(callback.from_user, callback.message.answer):
        return True
    await callback.answer()
    return False


@dp.callback_query(F.data == "m")
async def cb_menu(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    search_wait.discard(callback.from_user.id)
    await callback.answer()
    await callback.message.edit_text(MENU_TEXT, reply_markup=MENU)


@dp.callback_query(F.data.regexp(r"^tl:\d+$"))
async def cb_tests(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    search_wait.discard(callback.from_user.id)
    await callback.answer()
    is_adm = callback.from_user.id == ADMIN_ID
    if not list_tests():
        await callback.message.edit_text("Hozircha testlar yo'q.", reply_markup=kb([BACK_TO_MENU]))
        return
    page = int(callback.data.split(":")[1])
    await callback.message.edit_text("📚 Testni tanlang:", reply_markup=tests_keyboard(page, is_admin=is_adm))


@dp.callback_query(F.data == "ts")
async def cb_test_search(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    search_wait.add(callback.from_user.id)
    await callback.answer()
    await callback.message.edit_text(
        "🔍 Qidirilayotgan test nomidan biror so'z yozing (masalan: jinoyat):",
        reply_markup=kb([[("❌ Bekor qilish", "tl:0")]]),
    )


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


@dp.callback_query(F.data == "exam")
async def cb_exam(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return
    questions = load_mixed_questions(EXAM_QUESTIONS)
    if not questions:
        await callback.answer("Hozircha faol testlar yo'q.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(
        f"🎯 Imtihon rejimi — {len(questions)} ta aralash savol.\n"
        f"Har biriga {PRIVATE_SECONDS} soniya. To'xtatish uchun /stop"
    )
    start_private(user_id, "Imtihon (aralash)", questions, track_topics=True)


@dp.callback_query(F.data == "weak")
async def cb_weak_practice(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return
    per_test = user_topic_stats(user_id)
    weak_ids = [r["test_id"] for r in per_test if r["c"] * 100 // r["n"] < 60]
    if not weak_ids:
        weak_ids = [r["test_id"] for r in per_test if r["c"] * 100 // r["n"] < 80]
    if not weak_ids:
        await callback.answer("Barcha mavzularda natijangiz 80% dan yuqori 🎉", show_alert=True)
        return
    questions = load_mixed_questions(WEAK_BATCH, test_ids=weak_ids)
    if not questions:
        await callback.answer("Savollar topilmadi.", show_alert=True)
        return
    await callback.answer()
    await callback.message.edit_text(
        f"🎯 Zaif mavzular mashqi — {len(questions)} ta savol ({len(weak_ids)} ta mavzudan).\n"
        f"Har biriga {PRIVATE_SECONDS} soniya. To'xtatish uchun /stop"
    )
    start_private(user_id, "Zaif mavzular mashqi", questions, track_topics=True)


@dp.callback_query(F.data == "wlog")
async def cb_wrong_log(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    items = last_wrong.get(callback.from_user.id)
    if not items:
        await callback.answer("Xatolar ro'yxati topilmadi.", show_alert=True)
        return
    await callback.answer()
    lines = [f"📋 Oxirgi testdagi xatolar tahlili ({len(items)} ta):\n"]
    for i, it in enumerate(items, start=1):
        lines.append(f"{i}. {it['q']}")
        lines.append(f"❌ Siz: {it['chosen']}")
        lines.append(f"✅ To'g'ri: {it['correct']}")
        if it.get("exp"):
            lines.append(f"💡 Izoh: {it['exp']}")
        lines.append("")
    parts = split_message("\n".join(lines))
    for part in parts[:-1]:
        await callback.message.answer(part)
    await callback.message.answer(parts[-1], reply_markup=kb([BACK_TO_MENU]))


@dp.callback_query(F.data == "rem")
async def cb_reminder_menu(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    await callback.answer()
    text, markup = reminder_view(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data.regexp(r"^rems:\d+$"))
async def cb_reminder_set(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    hr = int(callback.data.split(":")[1])
    if not 0 <= hr <= 23:
        await callback.answer("Noto'g'ri soat.", show_alert=True)
        return
    with db:
        db.execute("UPDATE users SET reminder_hour = ? WHERE id = ?", (hr, callback.from_user.id))
    await callback.answer(f"Eslatma {hr:02d}:00 ga o'rnatildi!")
    text, markup = reminder_view(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


@dp.callback_query(F.data == "remoff")
async def cb_reminder_off(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    with db:
        db.execute("UPDATE users SET reminder_hour = NULL WHERE id = ?", (callback.from_user.id,))
    await callback.answer("Eslatma o'chirildi.")
    text, markup = reminder_view(callback.from_user.id)
    await callback.message.edit_text(text, reply_markup=markup)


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
    user = callback.from_user
    question_id = int(callback.data.split(":")[1])
    if db.execute("SELECT 1 FROM reports WHERE user_id = ? AND question_id = ?", (user.id, question_id)).fetchone():
        await callback.answer("Bu savol bo'yicha xabaringiz allaqachon yuborilgan.", show_alert=True)
        return
    row = db.execute(
        "SELECT q.*, t.title FROM questions q JOIN tests t ON t.id = q.test_id WHERE q.id = ?", (question_id,)
    ).fetchone()
    if row is None:
        await callback.answer("Bu savol allaqachon o'chirilgan.", show_alert=True)
        return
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
        f"Savol ID: {question_id} | Xabarlar: {total}",
        "",
        q["question"],
    ]
    lines += [f"{'✅' if i == q['correct'] else '▫️'} {chr(65 + i)}) {o}" for i, o in enumerate(q["options"])]
    if q["explanation"]:
        lines.append(f"Izoh: {q['explanation']}")
    await bot.send_message(
        ADMIN_ID,
        "\n".join(lines),
        reply_markup=kb([[("✏️ Tahrirlash", f"qe:{question_id}"), ("🗑 Savolni o'chirish", f"qd:{question_id}")]]),
    )


@dp.callback_query(F.data.in_({"err", "err_early"}))
async def cb_mistakes(callback: CallbackQuery):
    if not await callback_gate(callback):
        return
    user_id = callback.from_user.id
    if user_id in sessions:
        await callback.answer("Avval joriy testni tugating yoki /stop yuboring.", show_alert=True)
        return

    early = callback.data == "err_early"
    due_n, up_n, next_due = review_summary(user_id)
    if due_n == 0 and up_n == 0:
        await callback.answer("Tuzatilmagan xatolaringiz yo'q 🎉", show_alert=True)
        return

    if due_n == 0 and not early:
        dt_str = datetime.fromtimestamp(next_due, UZ_TZ).strftime("%d.%m %H:%M") if next_due else ""
        await callback.answer()
        await callback.message.edit_text(
            f"⏳ Hozircha muddati kelgan takrorlash savollari yo'q.\n"
            f"📅 Rejadagi savollar (1 → 3 → 7 kun): {up_n} ta\n"
            f"⏰ Eng yaqin takrorlash: {dt_str} (Toshkent vaqti)",
            reply_markup=kb([
                [("▶️ Muddatidan oldin mashq qilish", "err_early")],
                BACK_TO_MENU,
            ]),
        )
        return

    questions = due_reviews(user_id, include_upcoming=early)
    total_pool = len(questions)
    random.shuffle(questions)
    questions = questions[:MISTAKES_BATCH]
    await callback.answer()
    await callback.message.edit_text(
        f"🔁 Aqlli takrorlash (1 → 3 → 7 kun) — {len(questions)} ta savol (jami: {total_pool}).\n"
        f"3 bosqichdan to'g'ri o'tgan savol o'zlashtirilgan deb yopiladi. To'xtatish: /stop"
    )
    start_private(user_id, "Aqlli takrorlash", questions, is_review=True)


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
    text, markup = stats_view(callback.from_user.id)
    parts = split_message(text)
    for part in parts[:-1]:
        await callback.message.answer(part)
    await callback.message.edit_text(parts[-1], reply_markup=markup)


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
        if user.id == info["user_id"] and info["chosen"] is None:
            info["chosen"] = answer.option_ids[0]
            info["event"].set()
        return

    ok = answer.option_ids[0] == info["correct"]
    s = info["scores"].setdefault(user.id, {"name": user.full_name, "correct": 0, "answered": 0})
    s["answered"] += 1
    s["correct"] += ok
    upsert_user(user)
    record_answer(user.id, info["question_id"], ok)
    remember_member(info["chat_id"], user)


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


GROUP_COMMANDS = [
    ("test", "Mavzu tanlab test boshlash"),
    ("aralash", "Aralash test, masalan: /aralash 20"),
    ("duel", "1vs1 duelga chaqirish"),
    ("stop", "Testni to'xtatish"),
]
PRIVATE_COMMANDS = [("start", "Asosiy menyu"), ("stop", "Testni to'xtatish")]
ADMIN_COMMANDS = PRIVATE_COMMANDS + [
    ("azolar", "Ruxsatlar ro'yxati"),
    ("qosh", "Ruxsat berish: /qosh ID"),
    ("chiqar", "Bloklash: /chiqar ID"),
    ("nom", "Testni qayta nomlash: /nom ID Yangi nom"),
    ("hisobot", "7 kunlik faollik"),
    ("sinov", "Kunlik xabarlar namunasi"),
    ("baza", "Baza nusxasi"),
    ("id", "Chat ID"),
]


async def register_commands():
    """Yozish maydonidagi «/» menyusi: guruh, guruh admini, shaxsiy chat va bot admini uchun alohida."""
    for commands, scope in (
        (GROUP_COMMANDS, BotCommandScopeAllGroupChats()),
        (GROUP_COMMANDS + [("hamma", "Hammani belgilab chaqirish")], BotCommandScopeAllChatAdministrators()),
        (PRIVATE_COMMANDS, BotCommandScopeAllPrivateChats()),
        (ADMIN_COMMANDS, BotCommandScopeChat(chat_id=ADMIN_ID)),
    ):
        try:
            await bot.set_my_commands([BotCommand(command=c, description=d) for c, d in commands], scope=scope)
        except Exception:
            # Menyu chiqmasa ham bot ishlashi kerak
            logging.exception("Buyruqlar menyusi o'rnatilmadi (%s)", scope.type)


async def main():
    logging.basicConfig(level=logging.INFO)
    threading.Thread(target=keep_alive, daemon=True).start()
    spawn(reminder_loop())
    me = await bot.me()
    bot_info["username"] = me.username
    for gid in GROUP_IDS:
        chat = await bot.get_chat(gid)
        member = await bot.get_chat_member(gid, me.id)
        group_titles[gid] = chat.title or str(gid)
        if member.status == "administrator":
            access_group_ids.append(gid)
            logging.info("Guruh ulandi: %s (%s) — test tashlash va a'zolariga dostup", chat.title, gid)
        else:
            logging.warning(
                "Guruh ulandi: %s (%s) — faqat test tashlash. Bot admin emas (holati: %s), a'zolariga dostup berilmaydi",
                chat.title, gid, member.status,
            )
    # Guruhlar aniqlangandan keyin boshlanadi: a'zolarning ruxsati shu ro'yxat bo'yicha tekshiriladi
    spawn(daily_loop())
    await register_commands()
    logging.info("Baza: %s, faol testlar: %s", "PostgreSQL" if db.is_pg else DB_PATH, len(list_tests()))
    await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())


if __name__ == "__main__":
    asyncio.run(main())
