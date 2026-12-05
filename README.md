# lazy-quiz-bot

Telegram quiz bot (aiogram 3): guruhga vaqtli quiz, shaxsiy testlar, reyting, 1vs1 duel.

## Lokal ishga tushirish

```bash
pip install -r requirements.txt
cp .env.example .env   # qiymatlarni to'ldiring
python quiz_bot.py
```

## Sozlamalar (.env yoki hosting'dagi Environment Variables)

| O'zgaruvchi | Majburiy | Izoh |
|---|---|---|
| `BOT_TOKEN` | ha | @BotFather bergan token |
| `ADMIN_ID` | ha | Admin Telegram ID raqami |
| `GROUP_ID` | yo'q | Guruh ID lari, vergul bilan |
| `DB_PATH` | yo'q | SQLite baza joyi (default: `quiz.db`) |
| `PORT` | yo'q | Berilsa, `/` da "ok" qaytaradigan health server ochiladi |
| `PROXY` | yo'q | Faqat PythonAnywhere uchun: `http://proxy.server:3128` |

## Hostingga deploy (Railway / Render / Koyeb)

Repoda `Dockerfile` bor, hosting uni o'zi topib quradi.

1. Hostingda GitHub orqali kiring va **New project → Deploy from GitHub repo** → `lazy-quiz-bot` ni tanlang.
2. **Variables / Environment** bo'limiga `BOT_TOKEN`, `ADMIN_ID`, `GROUP_ID` ni kiriting (`.env` faylini push qilmang).
3. Servis turi:
   - **Railway**: oddiy servis, port kerak emas.
   - **Render / Koyeb**: *Web Service* tanlansa, `PORT` ni hosting o'zi beradi va health check `/` ga keladi.
4. **Bazani saqlash**: konteyner diski qayta deploy'da tozalanadi. Hostingda *Volume* (disk) ulang, masalan `/data` ga, va `DB_PATH=/data/quiz.db` qo'ying. Aks holda testlar va reyting har deploy'da o'chadi.
5. Bir vaqtda faqat **bitta** nusxa ishlasin (PythonAnywhere yoki kompyuterdagi botni to'xtating), aks holda Telegram `Conflict: terminated by other getUpdates request` xatosini beradi.
