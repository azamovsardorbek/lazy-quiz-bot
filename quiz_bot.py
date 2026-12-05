"""
Telegram Quiz Bot — matn yoki .txt fayldagi testlarni quiz qilib guruhga yuboradi.
Test oldidan guruhga ogohlantirish va 5 soniyalik teskari sanoq chiqadi.
Har bir savol 20 soniya ochiq turadi, keyingisi oldingisi yopilgandan keyin chiqadi.

O'rnatish:
    pip install aiogram==3.*
Ishga tushirish (Windows, start.bat ichida):
    set BOT_TOKEN=123456:ABC...
    set GROUP_ID=-1001111111111,-1002222222222   <- bir nechta guruh vergul bilan
    set ADMIN_ID=123456789
    python quiz_bot.py

Test formati (savollar orasida bitta bo'sh qator, to'g'ri javob oldida *):

    1. O'zbekiston poytaxti qaysi shahar?
    A) Samarqand
    *B) Toshkent
    C) Buxoro
    D) Xiva
    Izoh: 1930-yildan beri poytaxt Toshkent.
"""

import asyncio
import logging
import os
import re

from aiogram import Bot, Dispatcher, F
from aiogram.filters import CommandStart
from aiogram.types import CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, Message, PollAnswer

BOT_TOKEN = os.environ["BOT_TOKEN"]
# Kodga yozilgan guruhlar — start.bat dagi GROUP_ID ga qo'shimcha ravishda ishlatiladi
EXTRA_GROUP_IDS = [
    -1004357418763,
    -1003932125038,
]
_env_ids = [int(x) for x in os.environ.get("GROUP_ID", "").split(",") if x.strip()]
# Takrorlanganlarni olib tashlaymiz, tartib saqlanadi
GROUP_IDS = list(dict.fromkeys(_env_ids + EXTRA_GROUP_IDS))
ADMIN_ID = int(os.environ["ADMIN_ID"])

# Har bir savol shuncha soniya ochiq turadi (Telegram: 5–600)
QUESTION_SECONDS = 20
# Test boshlanishidan oldin teskari sanoq (soniya)
COUNTDOWN_SECONDS = 5
# Savol yopilgandan keyin keyingisigacha qo'shimcha pauza
GAP_SECONDS = 2

# Telegram cheklovlari
MAX_QUESTION = 300
MAX_OPTION = 100
MAX_EXPLANATION = 200
MIN_OPTIONS, MAX_OPTIONS = 2, 10

OPTION_RE = re.compile(r"^\s*(\*?)\s*([A-Ja-j])[\)\.]\s*(.+)$")
EXPLANATION_RE = re.compile(r"^\s*izoh\s*:\s*(.+)$", re.IGNORECASE)
NUMBER_PREFIX_RE = re.compile(r"^\s*\d+\s*[\.\)]\s*")

bot = Bot(BOT_TOKEN)
dp = Dispatcher()

# Guruh tanlanishini kutayotgan testlar: {kalit: matn}
pending: dict[str, str] = {}
# Bir vaqtda faqat bitta test to'plami yuboriladi
sending = asyncio.Lock()
# Yuborilgan quizlar: {poll_id: {"correct": to'g'ri variant indeksi, "scores": to'plam reytingi}}
active_polls: dict[str, dict] = {}
# Telegram xabari uzunligi chegarasi
MAX_MESSAGE = 4096
MEDALS = ["🥇", "🥈", "🥉"]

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
    f"• Har bir savolga {QUESTION_SECONDS} soniya"
)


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


async def send_quizzes(status: Message, chat_id: int, quizzes: list):
    """Quizlarni bittadan, har biri yopilgandan keyin yuboradi."""
    if sending.locked():
        await status.answer("⏳ Oldingi testlar hali yuborilmoqda. Tugashini kuting.")
        return

    async with sending:
        minutes = len(quizzes) * (QUESTION_SECONDS + GAP_SECONDS) // 60 + 1
        await status.answer(
            f"✅ {len(quizzes)} ta test yuborilmoqda.\n"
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
            active_polls[sent.poll.id] = {"correct": q["correct"], "scores": scores}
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


def countdown_text(total: int, left: int) -> str:
    head = (
        f"📢 DIQQAT! Test boshlanmoqda!\n\n"
        f"📋 Savollar soni: {total} ta\n"
        f"⏱ Har bir savolga: {QUESTION_SECONDS} soniya\n\n"
    )
    if left > 0:
        return head + f"⏳ Boshlanishiga: {left}"
    return head + "🚀 BOSHLADIK!"


async def countdown(chat_id: int, total: int):
    """Guruhga ogohlantirish yuborib, uni har soniyada teskari sanoq bilan yangilaydi."""
    msg = await bot.send_message(chat_id, countdown_text(total, COUNTDOWN_SECONDS))
    for left in range(COUNTDOWN_SECONDS - 1, -1, -1):
        await asyncio.sleep(1)
        await msg.edit_text(countdown_text(total, left))
    await asyncio.sleep(1)


def leaderboard(scores: dict, total: int) -> str:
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


async def receive_tests(message: Message, text: str):
    """Testni tekshiradi; guruh bitta bo'lsa darhol yuboradi, bir nechta bo'lsa tanlatadi."""
    quizzes, errors = parse_quizzes(text)

    if errors:
        await message.answer("❌ Xatolar topildi, hech narsa yuborilmadi:\n\n" + "\n".join(errors[:40]))
        return
    if not quizzes:
        await message.answer("Test topilmadi.\n\n" + FORMAT_HELP)
        return

    if len(GROUP_IDS) == 1:
        await send_quizzes(message, GROUP_IDS[0], quizzes)
        return

    key = str(message.message_id)
    pending[key] = text
    buttons = []
    for i, gid in enumerate(GROUP_IDS):
        chat = await bot.get_chat(gid)
        buttons.append([InlineKeyboardButton(text=chat.title or str(gid), callback_data=f"g:{i}:{key}")])
    buttons.append([InlineKeyboardButton(text="❌ Bekor qilish", callback_data=f"x:0:{key}")])

    await message.answer(
        f"📋 {len(quizzes)} ta test topildi. Qaysi guruhga yuboray?",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons),
    )


# Bot faqat admin bilan SHAXSIY chatda ishlaydi — guruhdagi xabarlarga javob bermaydi
PRIVATE_ADMIN = (F.chat.type == "private") & (F.from_user.id == ADMIN_ID)


@dp.message(CommandStart(), PRIVATE_ADMIN)
async def start(message: Message):
    await message.answer(FORMAT_HELP)


@dp.message(F.document, PRIVATE_ADMIN)
async def handle_file(message: Message):
    if not message.document.file_name.lower().endswith(".txt"):
        await message.answer("Faqat .txt fayl qabul qilinadi.")
        return
    file = await bot.download(message.document)
    await receive_tests(message, file.read().decode("utf-8-sig"))


@dp.message(F.text, PRIVATE_ADMIN)
async def handle_text(message: Message):
    await receive_tests(message, message.text)


@dp.callback_query(F.data.regexp(r"^[gx]:\d+:\d+$"), F.from_user.id == ADMIN_ID)
async def choose_group(callback: CallbackQuery):
    action, idx, key = callback.data.split(":")
    text = pending.pop(key, None)
    await callback.message.edit_reply_markup(reply_markup=None)

    if text is None:
        await callback.answer("Bu test allaqachon yuborilgan yoki bekor qilingan.", show_alert=True)
        return
    if action == "x":
        await callback.answer("Bekor qilindi")
        await callback.message.edit_text("❌ Bekor qilindi.")
        return

    gid = GROUP_IDS[int(idx)]
    chat = await bot.get_chat(gid)
    await callback.answer(f"{chat.title} guruhiga yuborilmoqda")
    await callback.message.edit_text(f"➡️ Guruh: {chat.title}")
    quizzes, _ = parse_quizzes(text)
    await send_quizzes(callback.message, gid, quizzes)


@dp.poll_answer()
async def on_answer(answer: PollAnswer):
    poll = active_polls.get(answer.poll_id)
    if poll is None or not answer.option_ids or answer.user is None:
        return
    user = answer.user
    s = poll["scores"].setdefault(user.id, {"name": user.full_name, "correct": 0, "answered": 0})
    s["answered"] += 1
    if answer.option_ids[0] == poll["correct"]:
        s["correct"] += 1


async def main():
    logging.basicConfig(level=logging.INFO)
    # Ishga tushishda har bir guruhni tekshiramiz: bot guruhda bo'lmasa, shu yerda aniq xato chiqadi
    for gid in GROUP_IDS:
        chat = await bot.get_chat(gid)
        logging.info("Guruh ulandi: %s (%s)", chat.title, gid)
    # poll_answer yangilanishlari reyting uchun kerak — aniq so'raymiz
    await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())


if __name__ == "__main__":
    asyncio.run(main())
