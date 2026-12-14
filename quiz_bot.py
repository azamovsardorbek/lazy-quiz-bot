"""
Telegram Quiz Bot — 3-versiya (Takomillashtirilgan).

Nimalar qila oladi:
  • Admin yuborgan .txt testni bazaga saqlaydi va guruhga vaqtli quiz (yoki aralash quiz) qilib tashlaydi.
  • Guruhda istalgan foydalanuvchi /test yoki /aralash orqali test boshlay oladi (/stop bilan to'xtatadi).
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
from aiogram.exceptions import TelegramForbiddenError, TelegramRetryAfter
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
QUESTION_SECONDS = 30
COUNTDOWN_SECONDS = 10
GAP_SECONDS = 2
PRIVATE_SECONDS = 30
PRIVATE_GAP = 2
PRIVATE_MAX_MISSED = 3
MISTAKES_BATCH = 20
EXAM_QUESTIONS = 30
WEAK_BATCH = 20
GROUP_MIXED_DEFAULT = 20
GROUP_MAX_USER_QUESTIONS = 30

# Aqlli takrorlash bosqichlari (kunlarda): 1 kun -> 3 kun -> 7 kun
STAGE_DAYS = (1, 3, 7)

# Duel sozlamalari
DUEL_QUESTIONS = 10
DUEL_SECONDS = 20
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

# Guruhlarda hozir ketayotgan testlar: {chat_id: {"starter_id", "starter_name", "stop", "stop_event"}}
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
    "/aralash 20 — guruhda 20 ta aralash test boshlash\n\n"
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


# ───────────────────────── Avtomatik kunlik eslatma (09:00) va savol (12:00) ─────────────────────────


def allowed_user_