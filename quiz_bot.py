"""
Telegram Quiz Bot — 2-versiya.

Nimalar qila oladi:
  • Admin yuborgan .txt testni bazaga saqlaydi va xohlasa guruhga vaqtli quiz qilib tashlaydi.
  • Ruxsati bor foydalanuvchilar shaxsiy xabarda testlarni mustaqil yechadi.
  • Umumiy va haftalik reyting, shaxsiy natijalar, xatolar ustida ishlash.
  • Dostup cheklangan: GROUP_ID dagi guruhlar a'zolari yoki admin tasdiqlagan odamlar kiradi.

O'rnatish:
    pip install aiogram==3.*
Ishga tushirish (Windows, start.bat ichida):
    set BOT_TOKEN=123456:ABC...
    set GROUP_ID=-1001111111111,-1002222222222   <- bir nechta guruh vergul bilan
    set ADMIN_ID=123456789
    python quiz_bot.py

Baza: quiz_bot.py yonida quiz.db fayli o'zi yaratiladi (DB_PATH bilan boshqa joy ko'rsatish mumkin).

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
import sqlite3
import time
from datetime import datetime
from functools import partial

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

# Guruhda har bir savol shuncha soniya ochiq turadi (Telegram: 5–600)
QUESTION_SECONDS = 23
# Guruhda test boshlanishidan oldin teskari sanoq (soniya)
COUNTDOWN_SECONDS = 10
# Guruhda savol yopilgandan keyin keyingisigacha qo'shimcha pauza
GAP_SECONDS = 3
# Shaxsiy testda har bir savolga vaqt va javobdan keyingi pauza
PRIVATE_SECONDS = 23
PRIVATE_GAP = 3
# Shaxsiy testda ketma-ket shuncha savol javobsiz qolsa, test to'xtatiladi
PRIVATE_MAX_MISSED = 3
# "Xatolarim" rejimida bir martada beriladigan savollar soni
MISTAKES_BATCH = 20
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

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY,
    name TEXT NOT NULL,
    username TEXT,
    status TEXT NOT NULL DEFAULT 'new',   -- new | pending | allowed | denied
    joined INTEGER NOT NULL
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
    options TEXT NOT NULL,                -- JSON ro'yxat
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
"""

db = sqlite3.connect(DB_PATH)
db.row_factory = sqlite3.Row
db.executescript(SCHEMA)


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
        test_id = db.execute("INSERT INTO tests (title, created) VALUES (?, ?)", (title, int(time.time()))).lastrowid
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
        "WHERE t.id = ? AND t.active = 1 GROUP BY t.id",
        (test_id,),
    ).fetchone()


def list_tests() -> list:
    return db.execute(
        "SELECT t.id, t.title, COUNT(q.id) AS n FROM tests t JOIN questions q ON q.test_id = t.id "
        "WHERE t.active = 1 GROUP BY t.id ORDER BY t.title"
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


def rating_rows(since: int) -> list:
    """Reyting: har bir savolga faqat birinchi urinish hisoblanadi."""
    return db.execute(
        "SELECT u.id, u.name, SUM(a.correct) AS pts, COUNT(*) AS tried "
        "FROM answers a JOIN users u ON u.id = a.user_id "
        "WHERE a.at >= ? AND a.id IN (SELECT MIN(id) FROM answers GROUP BY user_id, question_id) "
        "GROUP BY u.id HAVING pts > 0 ORDER BY pts DESC, tried ASC, u.name",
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
    session = {"stop": False, "event": None, "poll_id": None}
    sessions[user_id] = session
    task = asyncio.create_task(run_private(user_id, title, questions))
    session["task"] = task
    task.add_done_callback(partial(private_done, user_id))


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


@dp.message(Command("baza"), PRIVATE_ADMIN)
async def cmd_backup(message: Message):
    await message.answer_document(FSInputFile(DB_PATH), caption=f"Baza nusxasi — {datetime.now():%d.%m.%Y %H:%M}")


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
async def cmd_start(message: Message):
    if not await gate(message.from_user, message.answer):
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
    if not message.document.file_name.lower().endswith(".txt"):
        await message.answer("Faqat .txt fayl qabul qilinadi.")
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


async def main():
    logging.basicConfig(level=logging.INFO)
    me = await bot.me()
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
    logging.info("Baza: %s, faol testlar: %s", DB_PATH, len(list_tests()))
    # poll_answer yangilanishlari reyting uchun kerak — aniq so'raymiz
    await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())


if __name__ == "__main__":
    asyncio.run(main())
