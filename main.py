# Module: Anime Lovers V3 VIP Upgrade (API v1 Encrypted Session)
# Original by @NullRE, @Kuramamod, @bang_albin / Recode @HardSoftBrick
# Rewritten for Anime Lovers V3 1.3.6 by [G]tz
# Python 3.10+ | deps: requests (cryptography optional, AES/X25519 pure-python built in)
# v2: Expanded message bank — positive reduced to 10%, added silly/complaint/sarcastic/
#     relatable/hallucination/situational/venting/mixed-lang categories with weighted random.

import os
import sys
import json
import time
import random
import re
import base64
import hashlib
import hmac
import struct
import argparse
import threading
import queue
from datetime import datetime, timedelta, timezone

import requests

try:
    from colorama import Fore, Style, init as _color_init
    _color_init(autoreset=True)
except Exception:
    class _C:
        RESET = "\x1b[0m"
        CYAN = "\x1b[36m"
        MAGENTA = "\x1b[35m"
        WHITE = "\x1b[37m"
        GREEN = "\x1b[32m"
        RED = "\x1b[31m"
        BLUE = "\x1b[34m"
        YELLOW = "\x1b[33m"

    class _Fore:
        def __getattr__(self, name):
            return getattr(_C, name, "")

    class _Style:
        RESET_ALL = ""
        BRIGHT = ""

    class _Init:
        def __call__(self, *a, **kw):
            pass

    Fore = _Fore()
    Style = _Style()
    _color_init = _Init()


# ============================ Pure-Python AES-256-CBC ============================

_SBOX = (
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
)
_INV_SBOX = [0] * 256
for _i, _v in enumerate(_SBOX):
    _INV_SBOX[_v] = _i
_INV_SBOX = tuple(_INV_SBOX)
_RCON = (0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36, 0x6c, 0xd8, 0xab, 0x4d)


def _xtime(a):
    a <<= 1
    if a & 0x100:
        a ^= 0x11b
    return a & 0xff


def _mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        a = _xtime(a)
        b >>= 1
    return r


def _expand_key(key):
    nk = 8
    nr = 14
    w = [list(key[i * 4:i * 4 + 4]) for i in range(nk)]
    for i in range(nk, 4 * (nr + 1)):
        temp = list(w[i - 1])
        if i % nk == 0:
            temp = temp[1:] + temp[:1]
            temp = [_SBOX[b] for b in temp]
            temp[0] ^= _RCON[i // nk]
        elif i % nk == 4:
            temp = [_SBOX[b] for b in temp]
        w.append([w[i - nk][j] ^ temp[j] for j in range(4)])
    return [bytes(sum(w[r * 4:(r + 1) * 4], [])) for r in range(nr + 1)]


def _add_round_key(s, rk):
    return [s[i] ^ rk[i] for i in range(16)]


def _shift_rows(s):
    out = list(s)
    for r in range(1, 4):
        row = [s[c * 4 + r] for c in range(4)]
        row = row[r:] + row[:r]
        for c in range(4):
            out[c * 4 + r] = row[c]
    return out


def _inv_shift_rows(s):
    out = list(s)
    for r in range(1, 4):
        row = [s[c * 4 + r] for c in range(4)]
        row = row[-r:] + row[:-r]
        for c in range(4):
            out[c * 4 + r] = row[c]
    return out


def _mix_columns(s):
    out = list(s)
    for c in range(4):
        a0, a1, a2, a3 = s[c * 4:c * 4 + 4]
        out[c * 4 + 0] = _mul(a0, 2) ^ _mul(a1, 3) ^ a2 ^ a3
        out[c * 4 + 1] = a0 ^ _mul(a1, 2) ^ _mul(a2, 3) ^ a3
        out[c * 4 + 2] = a0 ^ a1 ^ _mul(a2, 2) ^ _mul(a3, 3)
        out[c * 4 + 3] = _mul(a0, 3) ^ a1 ^ a2 ^ _mul(a3, 2)
    return out


def _inv_mix_columns(s):
    out = list(s)
    for c in range(4):
        a0, a1, a2, a3 = s[c * 4:c * 4 + 4]
        out[c * 4 + 0] = _mul(a0, 14) ^ _mul(a1, 11) ^ _mul(a2, 13) ^ _mul(a3, 9)
        out[c * 4 + 1] = _mul(a0, 9) ^ _mul(a1, 14) ^ _mul(a2, 11) ^ _mul(a3, 13)
        out[c * 4 + 2] = _mul(a0, 13) ^ _mul(a1, 9) ^ _mul(a2, 14) ^ _mul(a3, 11)
        out[c * 4 + 3] = _mul(a0, 11) ^ _mul(a1, 13) ^ _mul(a2, 9) ^ _mul(a3, 14)
    return out


def _aes_encrypt_block(block, round_keys):
    s = list(block)
    s = _add_round_key(s, round_keys[0])
    for r in range(1, 14):
        s = [_SBOX[b] for b in s]
        s = _shift_rows(s)
        s = _mix_columns(s)
        s = _add_round_key(s, round_keys[r])
    s = [_SBOX[b] for b in s]
    s = _shift_rows(s)
    s = _add_round_key(s, round_keys[14])
    return bytes(s)


def _aes_decrypt_block(block, round_keys):
    s = list(block)
    s = _add_round_key(s, round_keys[14])
    for r in range(13, 0, -1):
        s = _inv_shift_rows(s)
        s = [_INV_SBOX[b] for b in s]
        s = _add_round_key(s, round_keys[r])
        s = _inv_mix_columns(s)
    s = _inv_shift_rows(s)
    s = [_INV_SBOX[b] for b in s]
    s = _add_round_key(s, round_keys[0])
    return bytes(s)


def _pkcs7_pad(data):
    n = 16 - (len(data) % 16)
    return data + bytes([n]) * n


def _pkcs7_unpad(data):
    if not data or len(data) % 16:
        raise ValueError("bad block")
    n = data[-1]
    if n < 1 or n > 16 or data[-n:] != bytes([n]) * n:
        raise ValueError("bad padding")
    return data[:-n]


def aes_cbc_encrypt(key, iv, plaintext):
    rk = _expand_key(key)
    data = _pkcs7_pad(plaintext)
    prev = iv
    out = bytearray()
    for i in range(0, len(data), 16):
        blk = bytes(a ^ b for a, b in zip(data[i:i + 16], prev))
        enc = _aes_encrypt_block(blk, rk)
        out += enc
        prev = enc
    return bytes(out)


def aes_cbc_decrypt(key, iv, ciphertext):
    rk = _expand_key(key)
    if not ciphertext or len(ciphertext) % 16:
        raise ValueError("bad ciphertext")
    prev = iv
    out = bytearray()
    for i in range(0, len(ciphertext), 16):
        blk = ciphertext[i:i + 16]
        dec = _aes_decrypt_block(blk, rk)
        out += bytes(a ^ b for a, b in zip(dec, prev))
        prev = blk
    return _pkcs7_unpad(bytes(out))


# ============================ CryptoJS / OpenSSL Salted ============================

def _evp_key_iv(passphrase, salt):
    pb = passphrase.encode() if isinstance(passphrase, str) else passphrase
    out = b""
    prev = b""
    while len(out) < 48:
        prev = hashlib.md5(prev + pb + salt).digest()
        out += prev
    return out[:32], out[32:48]


def encrypt_salted(passphrase, plaintext):
    if isinstance(plaintext, str):
        plaintext = plaintext.encode()
    salt = os.urandom(8)
    key, iv = _evp_key_iv(passphrase, salt)
    ct = aes_cbc_encrypt(key, iv, plaintext)
    return base64.b64encode(b"Salted__" + salt + ct).decode()


def decrypt_salted(passphrase, payload):
    try:
        raw = base64.b64decode(str(payload).strip(), validate=True)
    except Exception:
        return None
    if len(raw) < 32 or raw[:8] != b"Salted__":
        return None
    key, iv = _evp_key_iv(passphrase, raw[8:16])
    try:
        return aes_cbc_decrypt(key, iv, raw[16:]).decode("utf-8")
    except Exception:
        return None


# ============================ Pure-Python X25519 + HKDF ============================

_P25519 = 2 ** 255 - 19
_A24 = 121665


def x25519(scalar_bytes, u_bytes):
    k = bytearray(scalar_bytes)
    k[0] &= 248
    k[31] &= 127
    k[31] |= 64
    k = int.from_bytes(k, "little")
    x1 = int.from_bytes(u_bytes, "little") & ((1 << 255) - 1)
    x2, z2, x3, z3 = 1, 0, x1, 1
    swap = 0
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt
        a = (x2 + z2) % _P25519
        aa = a * a % _P25519
        b = (x2 - z2) % _P25519
        bb = b * b % _P25519
        e = (aa - bb) % _P25519
        c = (x3 + z3) % _P25519
        d = (x3 - z3) % _P25519
        da = d * a % _P25519
        cb = c * b % _P25519
        x3 = (da + cb) ** 2 % _P25519
        z3 = x1 * (da - cb) ** 2 % _P25519
        x2 = aa * bb % _P25519
        z2 = e * (aa + _A24 * e) % _P25519
    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    return (x2 * pow(z2, _P25519 - 2, _P25519) % _P25519).to_bytes(32, "little")


def hkdf_sha256(ikm, salt, info, length=32):
    prk = hmac.new(salt, ikm, hashlib.sha256).digest()
    okm = b""
    t = b""
    counter = 1
    while len(okm) < length:
        t = hmac.new(prk, t + info + bytes([counter]), hashlib.sha256).digest()
        okm += t
        counter += 1
    return okm[:length]


# ============================ API Client ============================

class AnimeLoversVIP:
    BASE = "https://api.animeverse.id/api/v1"
    V2_PASSPHRASE = "TIR9cVnmr1rxOqtGIztdGy2UX704PbZ2EHoJAhyeojolU3IZxZ4YEaPQcawSXvLq"
    HKDF_INFO = b"anilovers-enc-session-v3"
    APP_VERSION = "1.3.6"
    USER_AGENT = "Dart/3.9 (dart:io)"
    # (usecase, cooldown_detik, butuh_ref_id, label)
    FARM_USECASES = [
        ("episode_comment", 1200, True, "Komentar"),
        ("watch_episode", 1200, True, "Watch episode"),
        ("like_episode", 1200, True, "Like episode"),
        ("public_chat", 180, False, "Public chat"),
    ]
    STATE_FILE = "alv3_farm_state.json"
    TIMELINE_REACT_STATE_FILE = "alv3_timeline_react_state.json"
    CATALOG_FILE = "alv3_anime_catalog.json"
    TOKEN_CACHE = os.path.expanduser("~/.alv3_access_token.json")
    CHAT_WORDS = ["halo", "hai", "salam", "semangat", "mantap", "keren", "apik", "bagus",
                  "luar biasa", "salut", "terbaik", "asik", "seru", "anime", "animasi", "karya"]
    MAX_REF_LEN = 50

    # ---- Anti-spam sentence pools (original positive pools) ----
    COMMENT_EPISODE_SENTENCES = [
        "Salam hangat untuk semua fellow anime enjoyer!",
        "Episode kali ini seru juga, enak diikuti dari awal.",
        "Animation-nya halus, visualnya nyaman dilihat.",
        "Story development-nya terasa makin menarik.",
        "Character development di bagian ini cukup berkesan.",
        "Suka dengan detail kecil yang diselipkan di episode ini.",
        "OST-nya cocok banget dengan suasana adegannya.",
        "World building-nya makin terasa hidup.",
        "Pacing ceritanya pas, tidak terasa terburu-buru.",
        "Sinematografinya bagus, beberapa scene jadi memorable.",
        "Art style-nya punya ciri khas tersendiri.",
        "Voice acting-nya juga berhasil menghidupkan karakter.",
        "Chemistry antar karakternya terasa natural.",
        "Episode yang cocok dinikmati sambil santai.",
        "Bagian komedinya timing-nya pas, bikin senyum sendiri.",
        "Adegan action-nya seru dan mudah dinikmati.",
        "Lore ceritanya makin menarik untuk diikuti.",
        "Foreshadowing kecilnya menarik untuk diperhatikan.",
        "Salah satu episode yang punya banyak momen berkesan.",
        "Salut untuk semua yang terlibat dalam produksinya.",
        "Arigatou untuk episode yang menghibur ini!",
        "Konnichiwa, anime fans! Episode yang menyenangkan.",
        "Otsukaresama untuk para kreator, hasilnya apik.",
        "Good episode, keep up the great work!",
        "Really nice visuals and a fun story.",
        "This episode has such a cozy vibe.",
        "Un episodio muy entretenido, ¡buen trabajo!",
        "Très bel épisode, l'ambiance est réussie.",
        "Ein wirklich schöner Moment in dieser Folge.",
        "Sore ini ditemani episode yang pas banget.",
        "Pagi yang cerah jadi makin asik ditemani anime.",
        "Malam yang tenang, episode yang menyenangkan.",
        "Cuaca mendung paling pas ditemani cerita seru.",
        "Hujan di luar, anime di layar, suasana jadi nyaman.",
        "Semoga hari kalian sehangat suasana episode ini.",
        "Cerita yang bagus tidak selalu harus penuh kejutan.",
        "Kadang detail sederhana justru paling membekas.",
        "Pelan-pelan, ceritanya berhasil bikin ikut terbawa suasana.",
        "Respect untuk konsistensi kualitas animasinya.",
        "Sound design-nya bikin suasana terasa lebih hidup.",
        "Ekspresi karakternya detail dan terasa natural.",
        "Episode ini punya balance yang enak antara drama dan humor.",
        "Humornya ringan, cocok jadi hiburan setelah hari panjang.",
        "Plot-nya berkembang dengan cara yang menarik.",
        "Makin penasaran menikmati kelanjutan kisahnya.",
        "Semoga tim produksi selalu diberi kelancaran.",
        "Terima kasih sudah berbagi hiburan berkualitas.",
        "Keep creating, keep inspiring. Great work!",
        "Karya yang dibuat dengan hati selalu punya kesan.",
        "Satu episode, banyak hal menarik untuk diapresiasi.",
        "Bukan cuma visual, ceritanya juga punya daya tarik.",
        "Scene favorit hari ini, sederhana tapi berkesan.",
        "Nonton sebentar, eh malah ikut larut dalam ceritanya.",
        "Anime time is always a good time.",
        "Semangat terus untuk para animator dan storyteller!",
        "Mantap, episode ini berhasil menemani waktu istirahat.",
        "Sebuah karya tidak harus sempurna untuk bisa dinikmati.",
        "Kualitasnya terasa, apresiasi untuk seluruh tim.",
        "Sampai jumpa di episode berikutnya, tetap semangat!",
    ]
    COMMENT_TIMELINE_SENTENCES = [
        "Halo, salam hangat untuk sesama anime enjoyer!",
        "Hai minna, semoga hari kalian menyenangkan!",
        "Konnichiwa, salam kompak untuk komunitas anime.",
        "Ohayou gozaimasu, semoga pagimu penuh semangat!",
        "Konbanwa, selamat menikmati malam dengan hal positif.",
        "Arigatou sudah berbagi postingan yang menarik.",
        "Otsukaresama, semoga aktivitas hari ini lancar.",
        "Hola amigos, salam hangat dari sesama penikmat anime!",
        "Bonjour, semoga harimu berjalan dengan baik.",
        "Guten Tag, tetap semangat dan jaga kesehatan!",
        "안녕하세요, salam hangat untuk semuanya!",
        "你好, semoga hari ini membawa banyak hal baik.",
        "Postingan yang menarik, makasih sudah berbagi.",
        "Suka dengan vibe positif seperti ini.",
        "Keren, sederhana tapi tetap menarik.",
        "Nice post, semoga makin banyak karya seperti ini.",
        "Salute untuk kreativitas dan usaha di balik karya ini.",
        "Terima kasih sudah meramaikan timeline.",
        "Salam kenal untuk semua teman pecinta anime.",
        "Tetap kompak, tetap santun, tetap menikmati anime.",
        "Semoga harimu secerah langit pagi ini.",
        "Cuaca cerah, mood ikut cerah. Have a nice day!",
        "Mendung begini paling enak ditemani kopi dan anime.",
        "Hujan boleh turun, semangat jangan ikut redup.",
        "Selamat beristirahat untuk yang sudah melewati hari panjang.",
        "Semoga malam ini tenang dan penuh hal menyenangkan.",
        "Akhir pekan waktunya recharge dan menikmati hobi.",
        "Semoga semua urusan hari ini dimudahkan.",
        "Konten yang ringan seperti ini bikin timeline lebih hidup.",
        "Apresiasi untuk siapa pun yang sudah meluangkan waktu berkarya.",
        "Keep shining and keep doing what you love!",
        "Good vibes only, semoga energi baik kembali ke kalian.",
        "Small things can make a good day. Semangat!",
        "Karya bagus tidak perlu banyak kata, cukup dinikmati.",
        "Setiap orang punya cerita, setiap karya punya warna.",
        "Tetap rendah hati saat dipuji, tetap semangat saat berproses.",
        "Sedikit demi sedikit, hal baik akan menemukan jalannya.",
        "Senyum tipis, hati tenang, hari jadi lebih ringan.",
        "Hidup memang bukan anime, tapi tetap boleh punya plot twist baik.",
        "Kalau hari terasa berat, istirahat sebentar juga bagian dari progress.",
        "Beli roti di hari Selasa, semoga bahagia selalu menyapa.",
        "Jalan santai melihat pelangi, salam hangat untuk kalian hari ini.",
        "Minum teh ditemani biskuit, semoga harimu selalu good vibes.",
        "Ke toko membeli ketan, tetap semangat wahai teman-teman.",
        "Pergi sore melihat senja, semoga damai selalu menyertai kita.",
        "Nonton anime sambil rebahan, jangan lupa waktu dan kesehatan.",
        "Kalau ada salah kata, anggap saja bonus candaan sederhana.",
        "Bukan karakter utama, tapi tetap berusaha jadi versi terbaik.",
        "Level up pelan-pelan, yang penting tetap konsisten.",
        "No drama, just good stories and good company.",
        "Respect untuk semua selera anime, tiap orang punya favoritnya.",
        "Tim sub atau dub, yang penting sama-sama menikmati ceritanya.",
        "Waifu boleh banyak, tanggung jawab tetap satu. Hehe.",
        "Niatnya satu episode, tahu-tahu sudah masuk episode berikutnya.",
        "To be continued... semoga hari kalian juga punya ending bahagia.",
        "Postingan ini membawa sedikit warna di tengah kesibukan.",
        "Semoga kreativitasnya terus berkembang dan menginspirasi.",
        "Salam hangat, sehat selalu, dan jangan lupa bahagia.",
        "Terus berbagi hal baik, sekecil apa pun artinya.",
        "Stay kind, stay curious, and enjoy your favorite stories.",
        "Makasih sudah jadi bagian dari komunitas yang menyenangkan.",
    ]
    PUBLIC_CHAT_SENTENCES = [
        "Halo semuanya! Salam hangat untuk seluruh anime lovers.",
        "Hai minna-san, semoga hari kalian menyenangkan!",
        "Ohayou gozaimasu! Semangat menjalani aktivitas hari ini.",
        "Konnichiwa, salam kenal untuk teman-teman semua.",
        "Konbanwa! Selamat menikmati malam yang tenang.",
        "Arigatou sudah meramaikan komunitas ini, teman-teman.",
        "Otsukaresama untuk semuanya, jangan lupa istirahat.",
        "Hola amigos! Semoga kabar kalian baik-baik saja.",
        "Bonjour tout le monde, have a lovely day!",
        "안녕하세요! Salam hangat dari sesama anime fans.",
        "你好朋友们, semoga hari ini penuh keberuntungan.",
        "Good morning, anime community! Keep the good vibes.",
        "Good afternoon! Semoga aktivitas kalian lancar.",
        "Good evening, everyone. Enjoy your relaxing time!",
        "Selamat pagi, jangan lupa sarapan dan tetap semangat.",
        "Selamat siang, semoga pekerjaan dan aktivitas lancar.",
        "Selamat sore, waktunya tarik napas dan rehat sejenak.",
        "Selamat malam, semoga istirahat kalian berkualitas.",
        "Salam kompak untuk semua pencinta anime di sini.",
        "Senang bisa ikut meramaikan ruang obrolan ini.",
        "Semoga semuanya sehat, bahagia, dan dimudahkan urusannya.",
        "Tetap ramah, saling menghargai, dan nikmati obrolannya.",
        "Semoga hari kalian secerah matahari pagi.",
        "Cuaca cerah hari ini, semoga mood ikut cerah.",
        "Mendung bukan alasan untuk kehilangan semangat.",
        "Hujan-hujan paling nyaman ditemani minuman hangat dan anime.",
        "Panas sekali di luar, jangan lupa minum air putih.",
        "Angin sore terasa adem, semoga hati juga ikut teduh.",
        "Malam yang tenang cocok untuk menikmati episode favorit.",
        "Akhir pekan telah tiba, waktunya recharge energi.",
        "Semoga yang sedang berjuang diberi kemudahan dan kelancaran.",
        "Untuk yang sedang lelah, semoga segera menemukan waktu istirahat.",
        "Jangan lupa makan, minum, dan jaga kesehatan semuanya.",
        "One episode at a time, enjoy every little moment.",
        "Anime brings stories, community brings good memories.",
        "Keep calm and enjoy your favorite anime.",
        "Stay positive, stay humble, and keep smiling.",
        "Semoga timeline hari ini dipenuhi kabar baik.",
        "Salam hangat dari satu penikmat anime ke penikmat lainnya.",
        "Bukan siapa paling update, yang penting saling menghargai.",
        "Tim maraton anime hadir, tapi jangan lupa waktu tidur. Hehe.",
        "Niatnya rebahan sebentar, malah lanjut tiga episode. Klasik!",
        "Kalau hidup terasa seperti filler, semoga segera masuk arc bahagia.",
        "Semoga hari ini minim error dan maksimal good vibes.",
        "Semoga rezeki lancar seperti opening anime yang selalu semangat.",
        "Jangan skip makan seperti skip opening, kesehatan tetap utama.",
        "Beli kopi dekat perempatan, salam hangat untuk semua teman.",
        "Burung kecil hinggap di dahan, semoga bahagia sepanjang pekan.",
        "Jalan pagi melihat mentari, semoga damai menyertai hari ini.",
        "Makan roti bersama selai, semoga semua urusan selesai dengan baik.",
        "Satu senyum untuk hari ini, satu semangat untuk esok nanti.",
        "Pelan-pelan tidak apa-apa, asal tetap bergerak maju.",
        "Tidak harus sempurna untuk bisa menjadi berarti.",
        "Every day is a new episode. Make it a good one!",
        "May your day be peaceful and your playlist be great.",
        "Semangat terus, teman-teman. Kalian sudah melakukan yang terbaik.",
        "Terima kasih sudah menjaga suasana komunitas tetap nyaman.",
        "Mari berbagi rekomendasi dan apresiasi dengan santai.",
        "Salam sehat, salam damai, salam anime!",
        "Have a nice day, everyone. Take care!",
    ]
    EMOJIS = ["✨", "🎬", "🍀", "🌸", "🌤️", "🌧️", "☕", "📚", "🎧", "💫", "😊", "🙌", "👍", "❤️", "🔥", "😂"]

    # ============================ Bank Kalimat Tambahan (v2) ============================

    # --- Bobot kategori (total = 1.00) ---
    CATEGORY_WEIGHTS_DEFAULT = {
        "positive":      0.10,   # <- hanya 10% sesuai permintaan
        "silly":         0.25,
        "complaint":     0.20,
        "sarcastic":     0.15,
        "relatable":     0.12,
        "hallucination": 0.06,
        "situational":   0.06,
        "venting":       0.04,
        "mixed_lang":    0.02,
    }

    # --- Emoji pools per kategori (biar nada emoji ikut nyambung) ---
    EMOJIS_NEUTRAL = ["☕", "📚", "🎧", "🌤️", "🌧️", "😅", "🙃", "🤔", "😴", "💭"]
    EMOJIS_SAFE    = ["✨", "🌸", "☕", "📚", "🎧", "🌤️", "😊", "🙂"]
    EMOJI_BY_CATEGORY = {
        "positive":      "EMOJIS",
        "silly":         "EMOJIS",
        "complaint":     "EMOJIS_NEUTRAL",
        "sarcastic":     "EMOJIS_NEUTRAL",
        "relatable":     "EMOJIS_NEUTRAL",
        "hallucination": "EMOJIS",
        "situational":   "EMOJIS_SAFE",
        "venting":       "EMOJIS_NEUTRAL",
        "mixed_lang":    "EMOJIS",
    }

    SENTENCES_SILLY = [
        "Kadang mikir, kenapa ayam kalau nyebrang nggak pakai helm ya.",
        "Semalem mimpi jadi karakter anime, tapi cuma jadi NPC yang bisanya bilang 'hmm'.",
        "Aku bukan pemalas, aku cuma mode hemat energi.",
        "Kalau ada tombol undo di hidup, aku udah pencet dari tadi.",
        "Otakku kayak tab browser: kebanyakan kebuka, bingung mau dipakai yang mana.",
        "Aku dan bangun pagi itu kayak mantan — susah diajak ketemu.",
        "Kalau malas jadi olahraga, aku juara dunia.",
        "Tadi mau diet, tapi lihat bakso, ya sudah takdir.",
        "Kucingku lebih produktif dari aku — tidur 16 jam tetap dianggap lucu.",
        "Kalau hidup ini game, aku seringnya load save point.",
        "Semoga rezekimu mengalir deras, bukan seperti WiFi kos.",
        "Niatnya jadi orang sukses, tapi kasur memanggil lebih keras.",
        "Makan itu bukan sekadar kebutuhan, tapi seni. Aku seniman sejati.",
        "Aku tuh kayak sinyal HP: kadang penuh, kadang ilang, seringnya lemah.",
        "Semoga harimu seindah kucing yang rebahan tanpa beban.",
        "Niatnya satu episode, tahu-tahu sudah subuh. Klasik.",
        "Kadang iri sama WiFi — kalau lemah tetap dicari, kalau aku lemah disuruh istirahat.",
        "Kalau ada lomba rebahan, aku siap kirim perwakilan.",
        "Aku bukan orang yang tepat buat bangun pagi. Malam adalah zona nyaman.",
        "Kata orang hidup itu indah. Mungkin mereka lupa buka tagihan.",
        "Sukses itu 99% usaha, 1% tidak ketiduran di sofa.",
        "Niat olahraga tadi pagi, nyatanya olahraga jempol scroll layar.",
        "Setiap Senin alarm itu terasa seperti musuh terbesar. Kayak boss fight tanpa cheat.",
        "Mimpi punya waifu, realitanya dianterin kucing tetangga tiap pagi.",
        "Kalau capek bisa ditabung, mungkin aku sudah kaya. Sayangnya capeknya compounding.",
        "Hari ini target: beranjak dari kasur. Belum tercapai. Masih ada waktu sampai besok.",
        "Salah satu skill hidup underrated: bilang 'nanti dulu' tanpa rasa bersalah. Aku masih belajar.",
        "Beli kopi dekat perempatan, semoga rezeki ikut lancar. Ini bukan doa, ini rencana bisnis.",
        "Kalau usaha bisa dikonversi jadi EXP, aku mungkin sudah level maksimal. Sayangnya sistemnya beda.",
        "Aku bukan procrastinator. Aku cuma delay success biar makin dramatis.",
        "Satu episode bisa menyembuhkan banyak hal. Kecuali tugas numpuk. Itu butuh keajaiban.",
        "Kalau ada tombol mute untuk dunia, kadang pengen pencet sebentar. Tapi jangan, nanti anime nggak kedengeran.",
    ]

    SENTENCES_COMPLAINT = [
        "Hari ini berat, tapi besok pasti lebih ringan. Atau tidak. Yang penting jalanin.",
        "Capek rasanya kalau semuanya harus dikerjain sendiri.",
        "Kadang pengen istirahat dari semuanya, tapi kuota internet masih aktif. Lanjut aja.",
        "Tugas numpuk kayak piring kotor, bedanya nggak ada yang nyuciin.",
        "Kalau bangun tidur langsung lelah, itu tanda butuh libur. Atau butuh kopi.",
        "Ujian hidup kok nggak ada kisi-kisinya ya.",
        "Dompet tipis, keinginan tebal. Harapan satu-satunya yang tebal.",
        "Bukan malas, cuma recharging. Lama. Kayak HP baterai soak.",
        "Rencana produktif hari ini berubah jadi rencana rebahan. Fleksibilitas itu penting.",
        "Kadang yang paling melelahkan itu bukan kerjaannya, tapi niat buat mulai.",
        "Kalau libur dari kerjaan ada, libur dari overthinking nggak ada. Adil ya hidup.",
        "Semua orang bilang istirahat itu penting, tapi yang ngasih deadline nggak dengerin.",
        "Bangun pagi itu bukan susah, tapi berat. Bedanya tipis tapi penting.",
        "Hari ini pengen produktif, tapi kepala bilang 'besok aja ya'. Negosiasi gagal.",
        "Kalau ada tombol 'skip' buat hari yang berat, aku pencet dari tadi.",
        "Niat hati olahraga, nyatanya jalan ke kulkas doang. Minimal ada gerakan.",
        "Setiap buka laptop buat kerja, yang terpikir malah buka anime. Bukan salahku, itu refleks.",
        "Rasanya semua orang sibuk, kecuali aku yang sibuk mikirin kenapa aku nggak sibuk.",
        "Hari ini berhasil nggak ngapa-ngapain. Kemenangan kecil, tapi tetap kemenangan.",
        "Kadang pengen ngilang sebentar. Bukan kabur, cuma rehat. Tapi tetap bayar tagihan.",
        "Kalau mood bisa di-reboot kayak komputer, aku udah restart dari tadi.",
        "Kerjaan numpuk, tapi yang dikerjain malah baca komentar lama. Prioritas, ya.",
        "Mau nangis tapi nggak ada alasan jelas. Mau ketawa tapi nggak ada yang lucu. Ya udah, rebahan aja.",
        "Hidup itu kayak nunggu buffering: lama, bikin frustrasi, kadang stuck di 99%.",
        "Ada hari di mana rebahan adalah pencapaian. Hari ini contohnya.",
        "Tugas belum kelar, tapi setidaknya sudah mikirin berkali-kali. Usaha juga, kan.",
    ]

    SENTENCES_SARCASTIC = [
        "Mantap, hari ini juga terasa seperti hari biasa yang penuh perjuangan.",
        "Semangat sih semangat, tapi semangatnya juga butuh istirahat.",
        "Produktif itu relatif. Tidur juga produktif kalau dilihat dari sudut pandang tertentu.",
        "Bukan malas, tapi efisiensi energi. Istilah kerennya.",
        "Kalau malas dikasih penghargaan, aku sudah dapat Nobel.",
        "Hari ini berhasil bangun tepat waktu. Kemajuan luar biasa.",
        "Kata orang hidup itu indah. Mungkin mereka lupa buka tagihan.",
        "Kerja keras itu penting. Tapi kerja pintar lebih penting. Tidur paling penting.",
        "Kesuksesan itu 99% usaha, 1% tidak ketiduran di sofa.",
        "Aku nggak procrastinate, aku cuma delay success biar makin dramatis.",
        "Be grateful katanya. Ya aku bersyukur masih bisa rebahan tanpa gangguan.",
        "Kata orang, mimpi itu harus dikejar. Tapi kalau mimpinya tidur, ya dikejar juga susah.",
        "Ada hari di mana 'produktif' artinya berhasil bangun dari kasur. Hari ini contohnya.",
        "Kata orang, jangan menunda pekerjaan. Tapi yang bilang itu nggak tahu kondisi kasur aku.",
        "Hari ini rencananya produktif. Realita: exist. Minimal ada kemajuan.",
        "Semua orang bilang 'you only live once', tapi kok kerjanya doang yang banyak ya.",
        "Kalau usaha dihitung per kalori, aku mungkin sudah jadi atlet. Sayangnya otak nggak dihitung.",
        "Nasihat orang bijak: mulai dari hal kecil. Aku mulai dari rebahan kecil dulu.",
        "Kalau ada penghargaan 'paling lama menunda tanpa rasa bersalah', aku nominasi kuat.",
        "Hidup itu bukan lomba, tapi kadang rasanya kayak dikejar deadline terus.",
    ]

    SENTENCES_RELATABLE = [
        "Mager tingkat dewa: niatnya olahraga, akhirnya rebahan sambil nonton anime.",
        "Rebahan itu bukan malas, itu meditasi modern.",
        "Setiap buka laptop buat kerja, yang terpikir malah buka anime.",
        "Langkah kaki ini berat, seperti ada beban di hati... atau cuma males.",
        "Target hari ini: beranjak dari kasur. Belum tercapai. Masih ada waktu.",
        "Ada hari di mana rebahan adalah pencapaian. Hari ini contohnya.",
        "Produktif itu pilihan. Rebahan itu panggilan jiwa.",
        "Niatnya produktif, nyatanya rebahan. Minimal sudah mikirin produktif, itu usaha.",
        "Kalau disuruh pilih antara tidur atau nonton anime, aku pilih tidur sambil nonton anime.",
        "Mager itu seni. Dan aku senimannya.",
        "Setiap kali duduk di depan laptop, tiba-tiba kasur manggil-manggil. Aneh ya.",
        "Kadang yang bikin capek bukan kerjaannya, tapi mikirin kerjaannya.",
        "Alarm udah bunyi 5 kali. Aku dan alarm punya hubungan yang rumit.",
        "Salah satu skill hidup penting: tahu kapan harus rebahan tanpa rasa bersalah.",
        "Hari ini pengen ngapa-ngapain, tapi juga pengen nggak ngapa-ngapain. Dilema abadi.",
        "Kalau ada kursi goyang di surga, aku udah daftar duluan.",
        "Rencana hari ini: produktif. Realita: rebahan. Besok: coba lagi.",
        "Mager itu bukan penyakit, itu lifestyle. Yang penting tetap bahagia.",
        "Setiap bangun tidur, mikir: 'ah, masih ada kesempatan tidur lagi nggak ya?'",
        "Ada kalanya rebahan adalah bentuk self-care. Hari ini salah satunya.",
    ]

    SENTENCES_HALLUCINATION = [
        "Kalau aku jadi MC anime, judulnya mungkin 'Reinkarnasi Jadi Orang Malas Tapi Disayang Semua'.",
        "Suatu hari nanti bakal ada anime tentang hidupku. Genre: slice of life tanpa plot.",
        "Kalau doa bisa dipercepat kayak download, hidupku mungkin lebih enak. Tapi ya... proses.",
        "Mimpi jadi juragan anime, realitanya masih ngangsur kuota internet.",
        "Kalau bisa pilih kekuatan super, aku pilih kekuatan 'nggak butuh tidur'. Eh, itu udah kayak zombie.",
        "Kalau aku punya stand, mungkin namanya 'Silver Rebah'.",
        "Mimpi punya waifu, realitanya dianterin kucing tetangga tiap pagi.",
        "Kalau hidup ini visual novel, aku pasti sering salah pilih dialog. Reload terus.",
        "Kalau ada dunia isekai beneran, aku daftar. Tapi bawa kasur ya.",
        "Mimpi punya skill 'auto-selesai' untuk tugas. Realitanya belum ada update patch.",
        "Kalau bisa reinkarnasi jadi karakter anime, aku pilih yang tidur mulu tapi kuat.",
        "Kalau hidup punya cheat code, aku mau 'infinite motivation' atau minimal 'auto-bangun pagi'.",
    ]

    SENTENCES_SITUATIONAL = [
        "Cuaca hari ini: cerah, berkabut, penuh drama. Sama seperti hidup.",
        "Hujan di luar, malas di dalam. Harmoni yang sempurna.",
        "Panas banget, otak ikut mendidih. Kreativitas naik, tapi tetap males.",
        "Mendung kelabu seperti isi dompet akhir bulan.",
        "Angin sore terasa adem, semoga hatimu juga ikut teduh.",
        "Pagi cerah, kopi hangat, satu episode anime. Definisi bahagia versi simpel.",
        "Cuaca cerah, mood ikut cerah. Have a nice day!",
        "Hujan boleh turun, semangat jangan ikut redup.",
        "Panas di luar, jangan lupa minum air putih. Serius, jangan lupa.",
        "Malam yang tenang cocok untuk menikmati episode favorit.",
        "Angin malam terasa adem, semoga hati juga ikut tenang.",
        "Pagi ini cerah, semoga harimu juga cerah ya.",
    ]

    SENTENCES_VENTING = [
        "Hari ini capek, tapi setidaknya bisa nonton anime. Kemenangan kecil.",
        "Kadang pengen istirahat dari semuanya, tapi kuota internet masih aktif. Lanjut aja.",
        "Hari ini nggak produktif, tapi setidaknya nggak merugikan siapa-siapa. Prestasi.",
        "Kadang yang kita butuh cuma satu episode dan satu piring nasi goreng.",
        "Terima kasih untuk yang sudah bertahan hari ini. Kalian keren.",
        "Kalau hari ini berat, ingat: besok masih berat, tapi kopi masih ada.",
        "Kadang pengen cerita, tapi bingung mau cerita ke siapa. Ya udah, cerita ke sini aja.",
        "Hari ini bukan hari terbaik, tapi bukan juga terburuk. Rata-rata aja, dan itu nggak apa-apa.",
        "Kadang cuma butuh didengerin, bukan dikasih solusi. Tapi ya, kadang lupa minta.",
        "Nggak apa-apa kalau hari ini cuma bertahan. Itu juga bentuk keberanian.",
    ]

    SENTENCES_MIXED_LANG = [
        "Today is Monday. Mood: not Monday. Attitude: Monday anyway.",
        "Life is like anime, kadang filler, kadang plot twist, kadang bikin nangis.",
        "Semangat! Ganbatte! Fighting! ... Tapi rebahan dulu ya sebentar.",
        "Error 404: Motivation not found. Try again tomorrow.",
        "Loading... semangat... 99%... stuck di 99% kayak downloadan zaman dulu.",
        "Ganbatte kudasai! Semoga harimu menang melawan rasa malas.",
        "Keep going, even if 'going' itu cuma pindah dari kasur ke sofa.",
        "Good morning! Or as I like to call it: 'Alarm is a suggestion.'",
        "Stay positive, stay humble, but also stay in bed kalau memang butuh.",
        "One episode at a time, minna. Enjoy every little moment.",
        "Keep calm and watch anime. It's a valid coping mechanism.",
        "Have a nice day, everyone. Take care, jangan lupa makan.",
    ]

    def __init__(self, email=None, id_token=None, access_token=None):
        self.email = email
        self.id_token = id_token
        self.access_token = access_token
        self.user = None
        self.session_id = None
        self.session_passphrase = None
        self.session_expires = 0
        timeline_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
        self.timeline_react_blocked_until = float(timeline_state.get("react_blocked_until", timeline_state.get("blocked_until", 0)) or 0)
        self.timeline_comment_blocked_until = float(timeline_state.get("comment_blocked_until", 0) or 0)
        self.http = requests.Session()
        # Protect shared requests.Session and encrypted-session state across giveaway workers.
        self._request_lock = threading.RLock()
        self._state_lock = threading.Lock()
        self._thread_local = threading.local()
        self._session_cache = {}
        self._session_cache_lock = threading.Lock()
        self.log_verbose = False
        self._log_dedup = {}
        self._log_dedup_lock = threading.Lock()
        self.http.headers.update({
            "User-Agent": self.USER_AGENT,
            "Accept": "application/json",
        })

    # ---------- logging ----------
    def log(self, kind, message, dedup_key=None, dedup_window=3600):
        # Suppress TIMING logs unless verbose mode
        if message.startswith("[TIMING") and not getattr(self, "log_verbose", False):
            return
        # Deduplicate repeated messages (e.g., "aksi dilewati", "tidak ada giveaway")
        if dedup_key:
            with self._log_dedup_lock:
                last = self._log_dedup.get(dedup_key, 0)
                if time.time() - last < dedup_window:
                    return
                self._log_dedup[dedup_key] = time.time()
        ts = datetime.now().strftime("%H:%M:%S")
        colors = {
            "success": Fore.GREEN + "[+] ",
            "error": Fore.RED + "[-] ",
            "info": Fore.BLUE + "[!] ",
            "warn": Fore.YELLOW + "[*] ",
        }
        prefix = colors.get(kind, Fore.WHITE + "[*] ")
        print(f"{Fore.WHITE}[{ts}] {prefix}{message}{Style.RESET_ALL}")

    def banner(self):
        print(rf"""{Fore.CYAN}
    ___          _                __
   /   |  ____  (_)___ ___  ___  / /   ____ _   _____  __________
  / /| | / __ \/ / __ `__ \/ _ \/ /   / __ \ | / / _ \/ ___/ ___/
 / ___ |/ / / / / / / / / /  __/ /___/ /_/ / |/ /  __/ /  (__  )
/_/  |_/_/ /_/_/_/ /_/ /_/\___/_____/\____/|___/\___/_/  /____/
{Fore.MAGENTA}       >> VIP UPGRADE v1.3.6 - ENCRYPTED API v3 <<
{Fore.WHITE}------------------------------------------------------------{Style.RESET_ALL}""")

    # ---------- session layer ----------
    def _create_session(self):
        priv = os.urandom(32)
        pub = x25519(priv, (9).to_bytes(32, "little"))
        body = encrypt_salted(self.V2_PASSPHRASE, json.dumps({
            "client_public_key": base64.b64encode(pub).decode()
        }))
        res = self.http.post(
            f"{self.BASE}/auth/handshake",
            headers={"X-Enc-Ver": "2", "Content-Type": "application/json"},
            data=body,
            timeout=15,
        )
        text = res.text.strip()
        plain = decrypt_salted(self.V2_PASSPHRASE, text)
        if plain is None:
            raise RuntimeError(f"Handshake gagal didekripsi (HTTP {res.status_code})")
        hs = json.loads(plain)
        if not hs.get("success"):
            err = hs.get("error", {})
            raise RuntimeError(f"Handshake ditolak: {err.get('code')} - {err.get('message')}")
        data = hs["data"]
        server_pub = base64.b64decode(data["server_public_key"])
        if len(server_pub) != 32:
            raise RuntimeError("server_public_key bukan 32 byte")
        shared = x25519(priv, server_pub)
        key = hkdf_sha256(shared, pub + server_pub, self.HKDF_INFO, 32)
        self.session_id = data["session_id"]
        self.session_passphrase = base64.b64encode(key).decode()
        self.session_expires = int(data.get("expires_at") or 0)
        return self

    def ensure_session(self):
        if not self.session_id or time.time() >= self.session_expires - 120:
            self._create_session()
        return self

    def _raw_request(self, method, path, body=None, auth=False, extra_headers=None):
        self.ensure_session()
        headers = {
            "X-Enc-Ver": "3",
            "X-Enc-Session": self.session_id,
        }
        if auth and self.access_token:
            headers["Authorization"] = f"Bearer {self.access_token}"
        if extra_headers:
            headers.update(extra_headers)
        data = None
        if body is not None:
            headers["Content-Type"] = "application/json"
            data = encrypt_salted(self.session_passphrase, json.dumps(body))
        res = self.http.request(method, f"{self.BASE}{path}", headers=headers, data=data, timeout=20)
        text = res.text.strip()
        plain = decrypt_salted(self.session_passphrase, text)
        parsed = None
        if plain is not None:
            try:
                parsed = json.loads(plain)
            except Exception:
                parsed = plain
        else:
            parsed = text
        return res.status_code, parsed

    def _create_session_for(self, sess):
        """Handshake for a parallel session obj (not self)."""
        priv = os.urandom(32)
        pub = x25519(priv, (9).to_bytes(32, "little"))
        body = encrypt_salted(self.V2_PASSPHRASE, json.dumps({
            "client_public_key": base64.b64encode(pub).decode()
        }))
        res = sess["http"].post(
            f"{self.BASE}/auth/handshake",
            headers={"X-Enc-Ver": "2", "Content-Type": "application/json"},
            data=body,
            timeout=15,
        )
        plain = decrypt_salted(self.V2_PASSPHRASE, res.text.strip())
        if plain is None:
            raise RuntimeError(f"Handshake gagal (HTTP {res.status_code})")
        hs = json.loads(plain)
        if not hs.get("success"):
            err = hs.get("error", {})
            raise RuntimeError(f"Handshake ditolak: {err.get('code')} - {err.get('message')}")
        data = hs["data"]
        server_pub = base64.b64decode(data["server_public_key"])
        if len(server_pub) != 32:
            raise RuntimeError("server_public_key bukan 32 byte")
        shared = x25519(priv, server_pub)
        key = hkdf_sha256(shared, pub + server_pub, self.HKDF_INFO, 32)
        sess["session_id"] = data["session_id"]
        sess["passphrase"] = base64.b64encode(key).decode()
        sess["expires"] = int(data.get("expires_at") or 0)

    def _parallel_request(self, sess, method, path, body=None, auth=False, extra_headers=None):
        """HTTP request on a parallel session (no global lock)."""
        if not sess["session_id"] or time.time() >= sess["expires"] - 120:
            self._create_session_for(sess)
        headers = {
            "X-Enc-Ver": "3",
            "X-Enc-Session": sess["session_id"],
        }
        if auth and self.access_token:
            headers["Authorization"] = f"Bearer {self.access_token}"
        if extra_headers:
            headers.update(extra_headers)
        data = None
        if body is not None:
            headers["Content-Type"] = "application/json"
            data = encrypt_salted(sess["passphrase"], json.dumps(body))
        res = sess["http"].request(method, f"{self.BASE}{path}", headers=headers, data=data, timeout=20)
        text = res.text.strip()
        plain = decrypt_salted(sess["passphrase"], text)
        if plain is not None:
            try:
                return res.status_code, json.loads(plain)
            except Exception:
                return res.status_code, plain
        return res.status_code, text

    def _get_or_create_session(self, key):
        """Get cached parallel session by key, or create new."""
        if not hasattr(self, "_session_cache"):
            self._session_cache = {}
            self._session_cache_lock = threading.Lock()
        with self._session_cache_lock:
            sess = self._session_cache.get(key)
            if sess is None:
                sess = {
                    "http": requests.Session(),
                    "session_id": None,
                    "passphrase": None,
                    "expires": 0,
                }
                sess["http"].headers.update({
                    "User-Agent": self.USER_AGENT,
                    "Accept": "application/json",
                })
                self._session_cache[key] = sess
            return sess

    def request(self, method, path, body=None, auth=False, extra_headers=None):
        # Parallel path: if this thread has its own session, use it (no global lock).
        tl = getattr(self, "_thread_local", None)
        sess = getattr(tl, "session", None) if tl is not None else None
        if sess is not None:
            status, data = self._parallel_request(sess, method, path, body, auth, extra_headers)
            if status == 428 or (isinstance(data, dict) and data.get("error", {}).get("code") == "ENC_SESSION_REQUIRED"):
                sess["session_id"] = None
                status, data = self._parallel_request(sess, method, path, body, auth, extra_headers)
            return status, data
        # Default path: global lock (main loop, interactive menu, other tools)
        with self._request_lock:
            status, data = self._raw_request(method, path, body, auth, extra_headers)
            if status == 428 or (isinstance(data, dict) and data.get("error", {}).get("code") == "ENC_SESSION_REQUIRED"):
                self.session_id = None
                status, data = self._raw_request(method, path, body, auth, extra_headers)
            return status, data


    # ---------- endpoints ----------
    def login(self, email=None, id_token=None):
        email = email or self.email
        id_token = id_token or self.id_token
        if not email:
            raise ValueError("email wajib diisi")
        payload = {"email": email}
        if id_token:
            payload["id_token"] = id_token
        status, data = self.request("POST", "/auth/login", payload)
        if status == 200 and isinstance(data, dict) and data.get("success"):
            d = data.get("data") or {}
            self.access_token = d.get("access_token") or d.get("token")
            self.user = d.get("user")
            if self.access_token:
                self._save_json(self.TOKEN_CACHE, {"email": email, "access_token": self.access_token, "saved_at": int(time.time())})
            self.log("success", f"Login berhasil: {email}")
            return data
        err = data.get("error", {}) if isinstance(data, dict) else {}
        msg = err.get("message") or str(data)[:160]
        code = err.get("code") or status
        if code == "UNAUTHORIZED" and "Versi aplikasi" in msg:
            self.log("warn", "Login email-only sudah ditolak server. Butuh Google id_token (field: id_token).")
        else:
            self.log("error", f"Login gagal ({code}): {msg}")
        return None

    def profile(self):
        if not self.access_token:
            self.log("warn", "Belum ada access_token, login dulu.")
            return None
        status, data = self.request("GET", "/users/profile", auth=True)
        if status == 200 and isinstance(data, dict) and data.get("success"):
            self.user = data.get("data") or data
            return data.get("data")
        err = data.get("error", {}) if isinstance(data, dict) else {}
        if status == 401:
            self.access_token = None
            self.clear_cached_token()
            self.log("warn", "Access token tidak valid / expired, cache dihapus. Login lagi pakai id_token baru.")
            return None
        self.log("error", f"Profil gagal ({err.get('code', status)}): {err.get('message', str(data)[:120])}")
        return None

    def client_config(self):
        return self.request("GET", "/client-config")

    def vip_products(self):
        return self.request("GET", "/payment/products")

    def vip_benefits(self):
        return self.request("GET", "/vip/benefits")

    def payment_request(self, product_key):
        if not self.access_token:
            self.log("warn", "Payment butuh access_token.")
            return None
        status, data = self.request("POST", "/payment/request", {"product": product_key}, auth=True)
        return status, data

    def payment_iap_verify(self, product_id, purchase_token, package_name="com.aniverseid.animelovers"):
        if not self.access_token:
            self.log("warn", "Verifikasi IAP butuh access_token.")
            return None
        payload = {
            "product_id": product_id,
            "purchase_token": purchase_token,
            "package_name": package_name,
        }
        status, data = self.request("POST", "/payment/iap/verify", payload, auth=True)
        return status, data

    # ---------- leveling / EXP / VIP ----------
    def _auth_get(self, path):
        return self.request("GET", path, auth=True)

    def leveling_profile(self):
        status, data = self._auth_get("/users/leveling/profile")
        if status == 401:
            self.log("error", "Access token expired / tidak valid. Login ulang pakai id_token baru.")
            return None
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data")
        self.log("error", f"leveling/profile gagal ({status}): {str(data)[:160]}")
        return None

    def leveling_checkin_status(self):
        status, data = self._auth_get("/users/leveling/checkin")
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data")
        self.log("error", f"checkin status gagal ({status}): {str(data)[:160]}")
        return None

    def leveling_checkin_claim(self):
        status, data = self.request("POST", "/users/leveling/checkin", {}, auth=True)
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data")
        self.log("error", f"checkin gagal ({status}): {str(data)[:200]}")
        return None

    def leveling_exp(self, usecase, ref_id=None):
        body = {"usecase": usecase}
        if ref_id:
            body["ref_id"] = ref_id
        status, data = self.request("POST", "/users/leveling/exp", body, auth=True)
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data")
        return {"applied": False, "http_status": status, "error": data}

    def leveling_quests(self):
        status, data = self._auth_get("/users/leveling/quests")
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data") or []
        return None

    def leveling_quests_progress(self):
        status, data = self._auth_get("/users/leveling/quests/progress")
        if status == 200 and isinstance(data, dict) and data.get("success"):
            return data.get("data") or {}
        return None

    def leveling_quest_claim(self, quest_id):
        status, data = self.request("POST", f"/users/leveling/quests/{quest_id}/claim", {}, auth=True)
        return status, data

    def leveling_ledger(self):
        status, data = self._auth_get("/users/leveling/ledger")
        return data.get("data") if status == 200 and isinstance(data, dict) and data.get("success") else None

    def leveling_rank(self):
        status, data = self._auth_get("/users/leveling/rank")
        return data.get("data") if status == 200 and isinstance(data, dict) and data.get("success") else None

    def leveling_leaderboard(self):
        status, data = self._auth_get("/users/leveling/leaderboard")
        return data.get("data") if status == 200 and isinstance(data, dict) and data.get("success") else None

    def auto_checkin(self):
        st = self.leveling_checkin_status()
        if not st:
            return None
        if st.get("claimed_today"):
            return st
        res = self.leveling_checkin_claim()
        if res and res.get("applied"):
            self.log("success", f"Check-in berhasil: +{res.get('delta', 0)} EXP, streak {res.get('streak')}, VIP +{res.get('vip_days', 0)} hari")
        elif res and res.get("already_claimed"):
            self.log("info", "Check-in hari ini sudah diklaim.")
        return res

    def claim_ready_quests(self, quiet=False):
        prog = self.leveling_quests_progress()
        if not prog:
            return []
        claimed = []
        for q in prog.get("quests") or []:
            if not q.get("can_claim"):
                continue
            qid = q.get("id")
            st, data = self.leveling_quest_claim(qid)
            if st == 200 and isinstance(data, dict) and data.get("success"):
                d = data.get("data") or {}
                reward = d.get("reward_exp") or d.get("delta") or q.get("reward_exp", 0)
                self.log("success", f"Quest '{q.get('title')}' diklaim: +{reward} EXP")
                claimed.append((q, data))
            elif not quiet:
                err = data.get("error", {}) if isinstance(data, dict) else {}
                self.log("warn", f"Quest '{q.get('title')}' gagal: {err.get('message', st)}")
        return claimed

    def logout(self):
        self.access_token = None
        self.user = None

    # ---------- display ----------
    def format_date(self, epoch):
        try:
            epoch = int(epoch)
            if epoch > 10 ** 12:
                epoch //= 1000
            return datetime.fromtimestamp(epoch).strftime("%d %b %Y, %H:%M")
        except Exception:
            return str(epoch) if epoch else "N/A"

    def display_user(self, user=None):
        u = user or self.user
        if not isinstance(u, dict):
            self.log("warn", "Data user kosong / format tidak dikenali.")
            return
        def pick(*keys):
            for k in keys:
                if k in u and u[k] is not None:
                    return u[k]
            return None
        print(f"\n{Fore.YELLOW}┌─── Account Information ───┐")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}ID      : {pick('id', 'user_id', 'uid')}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}Email   : {pick('email')}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}Username: {u.get('user') or pick('username', 'name') or '-'}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}Level   : {pick('level', 'level_name')}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}Rank    : {pick('rank', 'rank_name', 'level_name')}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}VIP Lv  : {pick('vip_level', 'vipLevel', 'vip')}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}VIP Exp : {self.format_date(pick('vip_expired', 'vip_expired_at', 'vip_exp', 'vipExp'))}")
        print(f"{Fore.YELLOW}│ {Fore.WHITE}EXP     : {pick('total_exp', 'exp', 'experience')}")
        print(f"{Fore.YELLOW}└───────────────────────────┘{Style.RESET_ALL}\n")

    def show_products(self):
        status, data = self.vip_products()
        if status != 200 or not isinstance(data, dict) or not data.get("success"):
            self.log("error", f"Gagal ambil produk VIP ({status})")
            return
        products = data.get("data") or {}
        print(f"\n{Fore.CYAN}Daftar Paket VIP (harga IDR){Style.RESET_ALL}")
        for k in sorted(products):
            print(f"  {Fore.WHITE}{k:<20} : Rp {products[k]}")

    def display_leveling(self, p=None):
        p = p or self.leveling_profile()
        if not p:
            return None
        vip = p.get("vip") or 0
        vip_txt = "Tidak aktif" if not vip else f"Aktif (Lv {vip})"
        print(f"\n{Fore.CYAN}┌─── Level & EXP (Server) ───┐{Style.RESET_ALL}")
        print(f"  {Fore.WHITE}Level       : {p.get('level')} ({p.get('level_name')})")
        print(f"  {Fore.WHITE}Total EXP   : {p.get('total_exp')}")
        print(f"  {Fore.WHITE}Ke level    : {p.get('next_level')} ({p.get('next_level_name')}) butuh {p.get('exp_to_next')} EXP")
        print(f"  {Fore.WHITE}VIP         : {vip_txt}")
        print(f"  {Fore.WHITE}Multiplier  : x{p.get('exp_multiplier', 1)}")
        farm_keys = {u for u, _, _, _ in self.FARM_USECASES} | {"komentar_create", "watch_episode", "like_episode", "public_chat_message"}
        print(f"  {Fore.WHITE}Kuota hari ini:")
        for r in p.get("rules") or []:
            key = r.get("action_key")
            if key not in farm_keys:
                continue
            used = r.get("used_today", 0)
            lim = r.get("daily_limit", 0)
            lim_txt = lim if lim else "∞"
            print(f"    - {key:<22} +{r.get('amount', 0):<3} EXP  ({used}/{lim_txt})  cd {r.get('cooldown_seconds', 0)}s")
        for action, until in (("Like timeline", self.timeline_react_blocked_until), ("Komentar timeline", self.timeline_comment_blocked_until)):
            if until > time.time():
                remain = max(1, int(until - time.time()))
                print(f"    - {action:<22} TERDETEKSI TANPA EXP (reset 00:00 UTC, {remain}s)")
            else:
                print(f"    - {action:<22} pemantauan EXP aktif")
        print(f"{Fore.CYAN}└────────────────────────────┘{Style.RESET_ALL}")
        return p

    # ---------- persistence / cache ----------
    @staticmethod
    def _load_json(path, default):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            return default

    @staticmethod
    def _save_json(path, data):
        try:
            tmp = path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False)
            os.replace(tmp, path)
            return True
        except Exception:
            return False

    def _update_state(self, **updates):
        """Atomically update STATE_FILE with given keys (thread-safe)."""
        lock = getattr(self, "_state_lock", None)
        if lock is None:
            self._state_lock = threading.Lock()
            lock = self._state_lock
        with lock:
            state = self._load_json(self.STATE_FILE, {})
            state.update(updates)
            self._save_json(self.STATE_FILE, state)
            return state

    def load_cached_token(self):
        d = self._load_json(self.TOKEN_CACHE, {})
        if d.get("access_token"):
            self.access_token = d["access_token"]
            self.email = self.email or d.get("email")
            self.log("info", f"Pakai access_token cache ({self.email or '-'})")
            return d
        return None

    def clear_cached_token(self):
        try:
            os.remove(self.TOKEN_CACHE)
        except Exception:
            pass

    # ---------- katalog anime ----------
    def catalog(self, refresh=False):
        data = {} if refresh else self._load_json(self.CATALOG_FILE, {})
        if not data.get("series"):
            status, resp = self.request("GET", "/anime-list", auth=True)
            if status != 200 or not isinstance(resp, dict) or not resp.get("success"):
                self.log("error", f"Gagal ambil katalog anime ({status})")
                return data or {}
            series = resp.get("data") or []
            data = {"fetched_at": int(time.time()), "series": series}
            self._save_json(self.CATALOG_FILE, data)
            self.log("success", f"Katalog anime disimpan: {len(series)} judul")
        return data

    def series_episodes(self, series, refresh=False):
        cat = self.catalog()
        key = str(series.get("id"))
        entry = (cat.get("episodes") or {}).get(key)
        if entry and not refresh:
            return entry
        status, resp = self.request("GET", f"/series/{series['url']}", auth=True)
        if status != 200 or not isinstance(resp, dict) or not resp.get("success"):
            self.log("warn", f"Gagal ambil episode {series.get('judul')} ({status})")
            return None
        d = resp.get("data") or {}
        entry = {"url": series.get("url"), "judul": d.get("judul") or series.get("judul"), "episodes": d.get("episodes") or [], "fetched_at": int(time.time())}
        cat.setdefault("episodes", {})[key] = entry
        self._save_json(self.CATALOG_FILE, cat)
        return entry

    @staticmethod
    def season_of(title):
        m = re.search(r"(?:season|s)\s*(\d+)", title or "", re.I)
        return int(m.group(1)) if m else 1

    def next_episode_item(self):
        st = self._load_json(self.STATE_FILE, {"series_index": 0, "episode_index": 0, "used_refs": []})
        cat = self.catalog()
        series = cat.get("series") or []
        if not series:
            return None
        for _ in range(len(series)):
            si = st.get("series_index", 0) % len(series)
            s = series[si]
            entry = self.series_episodes(s)
            eps = (entry or {}).get("episodes") or []
            ei = st.get("episode_index", 0)
            if eps and ei < len(eps):
                ep = eps[ei]
                judul = (entry or {}).get("judul") or s.get("judul") or "Anime"
                now = datetime.now()
                suffix = f",Eps{ep.get('episode') or ep.get('indexEps') or ei + 1},S{self.season_of(judul)},{now.strftime('%H:%M %d-%m-%Y')}"
                budget = max(4, self.MAX_REF_LEN - len(suffix))
                ref = f"{judul[:budget]}{suffix}"
                st["episode_index"] = ei + 1
                used = st.setdefault("used_refs", [])
                used.append(ref)
                st["used_refs"] = used[-3000:]
                self._save_json(self.STATE_FILE, st)
                return {"id": ep.get("id"), "ref": ref, "judul": judul, "episode": ep.get("episode") or ep.get("indexEps") or ei + 1}
            st["series_index"] = (si + 1) % len(series)
            st["episode_index"] = 0
            self._save_json(self.STATE_FILE, st)
        return None

    def next_episode_ref(self):
        item = self.next_episode_item()
        return item["ref"] if item else None

    # ---------- timeline / giveaway ----------
    def timeline_feed(self, before_id=None, pages=1):
        items = []
        nxt = before_id
        for _ in range(pages):
            path = "/timeline/feed" + (f"?before_id={nxt}" if nxt else "")
            st, resp = self.request("GET", path, auth=True)
            if st != 200 or not isinstance(resp, dict) or not resp.get("success"):
                self.log("warn", f"timeline/feed gagal ({st})")
                break
            data = resp.get("data") or {}
            items.extend(data.get("items") or [])
            nxt = data.get("next_before_id")
            if not data.get("has_more") or not nxt:
                break
        return items

    def find_giveaways(self, pages=3):
        found = []
        for it in self.timeline_feed(pages=pages):
            g = it.get("giveaway")
            if g:
                g = dict(g)
                g["post_id"] = it.get("id")
                found.append(g)
        return found

    APP_PREFS = "/data/user/0/com.aniverseid.animelovers/shared_prefs/FlutterSharedPreferences.xml"

    def app_cached_chat_giveaways(self):
        import subprocess
        import html as _html
        xml = None
        for cmd in (["su", "-c", "cat " + self.APP_PREFS], ["cat", self.APP_PREFS]):
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
                if p.returncode == 0 and p.stdout:
                    xml = p.stdout
                    break
            except Exception:
                continue
        if not xml:
            return []
        out = []

        def walk(x):
            if isinstance(x, dict):
                g = x.get("giveaway")
                if isinstance(g, dict):
                    out.append(g)
                for v in x.values():
                    walk(v)
            elif isinstance(x, list):
                for v in x:
                    walk(v)

        for m in re.finditer(r'name="flutter\.(cache_(?:public|family)_chat[^"]*)"[^>]*>(.*?)</string>', xml, re.S):
            try:
                walk(json.loads(_html.unescape(m.group(2))))
            except Exception:
                continue
        return out

    def giveaway_status(self):
        st, d = self.request("GET", "/giveaways/status", auth=True)
        if st == 200 and isinstance(d, dict) and d.get("success"):
            return d.get("data") or []
        self.log("warn", f"giveaways/status gagal ({st})")
        return []

    def claim_giveaways(self, pages=3):
        """Scan all giveaway sources fully in parallel (own session each). Claim inline."""
        state = self._load_json(self.STATE_FILE, {})
        claimed = set(str(x) for x in (state.get("claimed_giveaways") or []))
        seen = set()
        processed = []
        newly_claimed = set()
        seen_lock = threading.Lock()
        claimed_lock = threading.Lock()
        result_lock = threading.Lock()
        self._claim_t0 = time.time()

        def _try_claim(giveaway, source_name):
            gid = giveaway.get("id")
            if gid is None:
                return
            gid = str(gid)
            detected_at = time.time()
            rel = detected_at - self._claim_t0

            with seen_lock:
                if gid in seen:
                    return
                seen.add(gid)

            self.log("info", f"[TIMING t+{rel:.2f}s] #{gid} DETECTED from {source_name}")

            with claimed_lock:
                if gid in claimed:
                    self.log("info", f"[TIMING] #{gid} SKIP already_claimed")
                    return

            if giveaway.get("claimed_by_me"):
                with claimed_lock:
                    claimed.add(gid)
                self.log("info", f"[TIMING] #{gid} SKIP claimed_by_me")
                return

            status = str(giveaway.get("status") or "").lower()
            if status and status not in ("active", "ongoing", "open", "available"):
                self.log("info", f"[TIMING] #{gid} SKIP status={status}")
                return

            try:
                slots = int(giveaway.get("slots") or 0)
                used = int(giveaway.get("claimed") or 0)
            except (TypeError, ValueError):
                slots, used = 0, 0
            if slots > 0 and used >= slots:
                self.log("info", f"[TIMING] #{gid} SKIP slots_full={used}/{slots}")
                return

            claim_started = time.time()
            code, response = self.request("POST", f"/giveaways/{gid}/claim", {}, auth=True)
            claim_done = time.time()
            rel_done = claim_done - self._claim_t0

            ok = (code == 200 and isinstance(response, dict) and response.get("success"))

            with result_lock:
                processed.append((gid, code))

            if ok:
                with claimed_lock:
                    claimed.add(gid)
                    newly_claimed.add(gid)
                    snapshot = sorted(claimed)
                self._update_state(claimed_giveaways=snapshot)
                data = response.get("data") or {}
                days = data.get("days") or giveaway.get("days")
                self.log("success", f"Giveaway #{gid} diklaim dari {source_name}: +{days} hari VIP (t+{rel_done:.2f}s)")
            else:
                error = response.get("error") if isinstance(response, dict) else {}
                error = error or {}
                message = str(error.get("message") or response)[:140]
                low = message.lower()
                terminal = any(t in low for t in (
                    "sudah", "habis", "berakhir", "expired",
                    "already claimed", "no slots"
                ))
                if terminal:
                    with claimed_lock:
                        claimed.add(gid)
                        snapshot = sorted(claimed)
                    self._update_state(claimed_giveaways=snapshot)
                self.log("warn", f"Giveaway #{gid} gagal (t+{rel_done:.2f}s): {message}")

        def scan_and_claim(key, name, func):
            if not hasattr(self, "_thread_local"):
                self._thread_local = threading.local()
            sess = self._get_or_create_session(key)
            self._thread_local.session = sess
            started = time.time()
            try:
                items = func() or []
                elapsed = time.time() - started
                rel = time.time() - self._claim_t0
                if items:
                    self.log("info", f"{len(items)} giveaway ditemukan dari {name} ({elapsed:.2f}s)", dedup_key=f"found_{name}_{len(items)}", dedup_window=600)
                self.log("info", f"[TIMING t+{rel:.2f}s] scanner {name} FINISHED (dur={elapsed:.2f}s)")
                for g in items:
                    if not isinstance(g, dict):
                        continue
                    try:
                        _try_claim(g, name)
                    except Exception as exc:
                        self.log("warn", f"Claim #{g.get('id')} error: {exc}")
            except Exception as exc:
                self.log("warn", f"Scan giveaway {name} error: {exc}")
            finally:
                self._thread_local.session = None

        sources = [
            ("status server", self.giveaway_status),
            ("timeline", lambda: self.find_giveaways(pages)),
            ("cache chat", self.app_cached_chat_giveaways),
            ("chat publik", self.chat_giveaways),
        ]

        threads = []
        for key, func in sources:
            t = threading.Thread(target=scan_and_claim, args=(key, key, func), name=f"scan-{key.replace(' ', '_')}", daemon=True)
            t.start()
            threads.append(t)
        for t in threads:
            t.join()

        with claimed_lock:
            snapshot = sorted(claimed)
        self._update_state(claimed_giveaways=snapshot)
        if not processed:
            self.log("info", "Tidak ada giveaway aktif yang berhasil diproses untuk klaim.", dedup_key="no_giveaway_active", dedup_window=600)
        return processed, seen, newly_claimed

    def _timeline_exp_snapshot(self):
        profile = self.leveling_profile()
        if not isinstance(profile, dict):
            return None
        try:
            return int(profile.get("total_exp"))
        except (TypeError, ValueError):
            return None

    def _timeline_exp_mark_no_gain(self, action, before, after):
        if before is None or after is None or after > before:
            if not hasattr(self, "_timeline_retry_count"):
                self._timeline_retry_count = {}
            self._timeline_retry_count[action] = 0
            return False
        if not hasattr(self, "_timeline_retry_count"):
            self._timeline_retry_count = {}
        count = self._timeline_retry_count.get(action, 0) + 1
        self._timeline_retry_count[action] = count
        # Rolling backoff: 15m, 30m, 1h, 2h, 4h (max 4 jam) — sesuai pola "pulih X jam lagi"
        backoff_sec = min(900 * (2 ** (count - 1)), 4 * 3600)
        until = time.time() + backoff_sec
        if action == "like":
            self.timeline_react_blocked_until = max(self.timeline_react_blocked_until, until)
        else:
            self.timeline_comment_blocked_until = max(self.timeline_comment_blocked_until, until)
        self._save_json(self.TIMELINE_REACT_STATE_FILE, {
            "react_blocked_until": self.timeline_react_blocked_until,
            "comment_blocked_until": self.timeline_comment_blocked_until,
            "reason": f"{action}_accepted_without_exp",
        })
        label = "like" if action == "like" else "komentar"
        mins = int(backoff_sec / 60)
        self.log("warn", f"Aksi {label} diterima server, EXP tidak bertambah ({before} -> {after}). Rolling kuota/limit, coba lagi {mins} menit lagi.")
        # Sinkron _last_rules ke daily_limit biar gate lokal skip tanpa nunggu profile refresh
        try:
            if hasattr(self, "_last_rules") and self._last_rules:
                key = "timeline_react" if action == "like" else "timeline_comment"
                r = self._last_rules.get(key)
                if r:
                    r["used_today"] = r.get("daily_limit") or r.get("used_today", 0)
        except Exception:
            pass
        return True

    def _timeline_action_blocked(self, action):
        until = self.timeline_react_blocked_until if action == "like" else self.timeline_comment_blocked_until
        if until <= time.time():
            return False
        remain = max(1, int(until - time.time()))
        label = "like" if action == "like" else "komentar"
        self.log("info", f"Aksi {label} timeline dilewati (rolling backoff, sisa {remain}s).", dedup_key=f"tl_skip_{action}", dedup_window=1800)
        return True

    def timeline_comment(self, post_id, text=None, post_type=1):
        if text is None:
            text = self._anti_spam_text("timeline_comment", self.COMMENT_TIMELINE_SENTENCES)
        st, d = self.request(
            "POST", f"/timeline/posts/{post_id}/comments",
            {"text": text, "parent_id": 0, "media_url": ""},
            auth=True
        )
        return st, d, text


    def _timeline_reaction_block(self, status, data):
        err = data.get("error") if isinstance(data, dict) else {}
        err = err if isinstance(err, dict) else {}
        details = err.get("details") if isinstance(err.get("details"), dict) else {}
        payload = data.get("data") if isinstance(data, dict) and isinstance(data.get("data"), dict) else {}
        code = str(err.get("code") or data.get("code") or data.get("reason") or "").upper() if isinstance(data, dict) else ""
        msg = str(err.get("message") or data.get("message") or "").lower() if isinstance(data, dict) else ""
        quota_words = ("DAILY_LIMIT", "QUOTA_EXCEEDED", "LIMIT_REACHED", "COOLDOWN", "RATE_LIMIT")
        quota_text = ("daily limit", "quota", "cooldown", "kuota", "batas harian", "terlalu cepat")
        is_block = status == 429 or any(word in code for word in quota_words) or any(word in msg for word in quota_text)
        if not is_block:
            return 0
        retry = (details.get("retry_after") or details.get("retry_in") or err.get("retry_after") or err.get("retry_in") or data.get("retry_after") or data.get("retry_in") or payload.get("retry_after") or payload.get("retry_in")) if isinstance(data, dict) else None
        if retry:
            until = time.time() + max(1, int(retry)) + 1
        elif any(word in code for word in ("DAILY_LIMIT", "QUOTA_EXCEEDED", "LIMIT_REACHED")) or "daily limit" in msg or "kuota" in msg or "batas harian" in msg:
            until = self._next_utc_midnight()
        else:
            until = time.time() + 900
        self.timeline_react_blocked_until = max(self.timeline_react_blocked_until, until)
        self._save_json(self.TIMELINE_REACT_STATE_FILE, {
            "react_blocked_until": self.timeline_react_blocked_until,
            "comment_blocked_until": self.timeline_comment_blocked_until,
            "reason": code or msg or str(status),
        })
        return max(1, int(self.timeline_react_blocked_until - time.time()))

    def react_timeline_post(self, post_id, kind=1):
        if time.time() < self.timeline_react_blocked_until:
            return 0, {"blocked": True, "retry_in": int(self.timeline_react_blocked_until - time.time())}
        st, d = self.request("PUT", f"/timeline/posts/{post_id}/reaction", {"kind": kind}, auth=True)
        ok = st == 200 and isinstance(d, dict) and d.get("success")
        if ok:
            self.log("success", f"Reaksi (kind={kind}) dikirim ke post #{post_id}")
        else:
            wait = self._timeline_reaction_block(st, d)
            if wait:
                self.log("warn", f"Kuota/cooldown reaksi aktif. Reaksi dihentikan selama {wait} detik; tidak mencoba postingan lain.")
            else:
                self.log("warn", f"Reaksi post #{post_id} gagal ({st}): {str(d)[:120]}")
        return st, d

    def react_timeline_posts(self, max_posts=2, kind=1, pages=2):
        if self._timeline_action_blocked("like"):
            return 0
        if time.time() < self.timeline_react_blocked_until:
            wait = max(1, int(self.timeline_react_blocked_until - time.time()))
            self.log("info", f"Reaksi timeline dilewati; cooldown/kuota tersisa {wait} detik.")
            return 0

        # Gate kuota dari _last_rules (defensive — kalau profile belum refresh)
        rules = getattr(self, "_last_rules", None)
        if rules is None:
            rules = {}
            self._last_rules = rules
        rq = rules.get("timeline_react")
        if rq is None:
            rq = {}
            rules["timeline_react"] = rq
        lim = int(rq.get("daily_limit") or 0)
        local_used = int(rq.get("used_today") or 0)

        if lim and local_used >= lim:
            self.log("info", f"Reaksi timeline: kuota harian habis ({local_used}/{lim}), tunggu reset.", dedup_key="tl_react_quota2", dedup_window=3600)
            return 0

        done = 0
        for it in self.timeline_feed(pages=pages):
            if done >= max_posts or self._timeline_action_blocked("like"):
                break
            if lim and (local_used + done) >= lim:
                self.log("info", f"Reaksi timeline: kuota lokal penuh ({local_used+done}/{lim}), stop batch.", dedup_key="tl_react_quota_local", dedup_window=3600)
                break
            if it.get("is_mine") or it.get("my_reaction"):
                continue
            tl_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
            reacted_posts = set(str(x) for x in (tl_state.get("timeline_reacted_posts") or []))
            pid_str = str(it.get("id"))
            if pid_str in reacted_posts:
                continue
            before_exp = self._timeline_exp_snapshot()
            st, d = self.react_timeline_post(it.get("id"), kind)
            if st == 200 and isinstance(d, dict) and d.get("success"):
                reacted_posts.add(pid_str)
                tl_state["timeline_reacted_posts"] = sorted(reacted_posts)[-500:]
                self._save_json(self.TIMELINE_REACT_STATE_FILE, tl_state)
                done += 1
                local_used += 1
                rq["used_today"] = local_used  # optimistic update
            if isinstance(d, dict) and d.get("blocked"):
                break
            if st == 200 and isinstance(d, dict) and d.get("success"):
                after_exp = self._timeline_exp_snapshot()
                if self._timeline_exp_mark_no_gain("like", before_exp, after_exp):
                    break
            elif self.timeline_react_blocked_until > time.time():
                break
            time.sleep(1)
        return done


    # ---------- smart context: BMKG Jabodetabek + AniList ----------
    SMART_REGION_SOURCE = "https://raw.githubusercontent.com/dwirx/bmkg-api/main/base.csv"
    SMART_BMKG_URL = "https://api.bmkg.go.id/publik/prakiraan-cuaca?adm4={}"
    SMART_ANILIST_URL = "https://graphql.anilist.co"
    SMART_CACHE_FILE = "alv3_smart_context_cache.json"
    SMART_REGION_KEYWORDS = {
        "Jakarta Pusat": ("jakarta pusat", "kota adm. jakarta pusat"),
        "Jakarta Utara": ("jakarta utara", "kota adm. jakarta utara"),
        "Jakarta Barat": ("jakarta barat", "kota adm. jakarta barat"),
        "Jakarta Selatan": ("jakarta selatan", "kota adm. jakarta selatan"),
        "Jakarta Timur": ("jakarta timur", "kota adm. jakarta timur"),
        "Kepulauan Seribu": ("kepulauan seribu",),
        "Kota Bogor": ("kota bogor",),
        "Kabupaten Bogor": ("kabupaten bogor", "kab. bogor"),
        "Depok": ("kota depok", "depok"),
        "Kota Tangerang": ("kota tangerang",),
        "Kabupaten Tangerang": ("kabupaten tangerang", "kab. tangerang"),
        "Tangerang Selatan": ("tangerang selatan", "kota tangerang selatan"),
        "Kota Bekasi": ("kota bekasi",),
        "Kabupaten Bekasi": ("kabupaten bekasi", "kab. bekasi"),
    }

    def _smart_cache(self):
        data = self._load_json(self.SMART_CACHE_FILE, {})
        return data if isinstance(data, dict) else {}

    def _smart_save_cache(self, data):
        try:
            self._save_json(self.SMART_CACHE_FILE, data)
        except Exception:
            pass

    def _smart_region_samples(self):
        import csv
        import io
        cache = self._smart_cache()
        cached = cache.get("regions")
        if isinstance(cached, dict) and time.time() - float(cached.get("saved_at") or 0) < 30 * 86400:
            return cached.get("items") or []
        response = requests.get(self.SMART_REGION_SOURCE, timeout=20,
                                headers={"User-Agent": self.USER_AGENT})
        response.raise_for_status()
        reader = csv.DictReader(io.StringIO(response.text))
        rows = list(reader)
        selected, used = [], set()
        for region, aliases in self.SMART_REGION_KEYWORDS.items():
            match = None
            for row in rows:
                normalized = {str(k).lower().strip(): str(v).strip() for k, v in row.items() if v is not None}
                code = next((normalized[k] for k in ("code", "adm4", "kode", "kode_wilayah", "bmkg_adm4", "kode_adm4") if normalized.get(k)), "")
                if not re.fullmatch(r"\d{2}\.\d{2}\.\d{2}\.\d{4}", code):
                    code = next((v for v in normalized.values()
                                 if re.fullmatch(r"\d{2}\.\d{2}\.\d{2}\.\d{4}", v)), "")
                if not code:
                    continue
                blob = " ".join(normalized.values()).lower()
                if any(alias in blob for alias in aliases):
                    match = {"name": region, "code": code}
                    break
            if match and match["code"] not in used:
                selected.append(match)
                used.add(match["code"])
        if selected:
            cache["regions"] = {"saved_at": time.time(), "items": selected}
            self._smart_save_cache(cache)
        return selected

    def _smart_bmkg_summary(self):
        cache = self._smart_cache()
        saved = cache.get("weather")
        if isinstance(saved, dict) and time.time() - float(saved.get("saved_at") or 0) < 3 * 3600:
            return saved.get("summary") or ""
        regions = self._smart_region_samples()
        if not regions:
            return ""
        descriptions = []
        for region in regions:
            try:
                r = requests.get(self.SMART_BMKG_URL.format(region["code"]), timeout=12,
                                 headers={"User-Agent": self.USER_AGENT})
                r.raise_for_status()
                payload = r.json()
                groups = (payload.get("data") or [{}])[0].get("cuaca") or []
                entries = [entry for group in groups if isinstance(group, list)
                           for entry in group if isinstance(entry, dict)]
                if not entries:
                    continue
                now = datetime.now()
                future = []
                for entry in entries:
                    stamp = entry.get("local_datetime") or entry.get("datetime") or ""
                    try:
                        dt = datetime.fromisoformat(str(stamp).replace("Z", "+00:00"))
                        if dt.tzinfo:
                            dt = dt.astimezone().replace(tzinfo=None)
                        if dt >= now:
                            future.append((dt, entry))
                    except Exception:
                        continue
                chosen = future[0][1] if future else entries[0]
                desc = chosen.get("weather_desc") or chosen.get("weather_desc_en") or "berawan"
                descriptions.append((region["name"], str(desc).lower()))
                time.sleep(1.05)
            except Exception:
                continue
        if not descriptions:
            return ""
        rainy = sum(1 for _, d in descriptions if any(x in d for x in ("hujan", "thunderstorm", "rain")))
        clear = sum(1 for _, d in descriptions if any(x in d for x in ("cerah", "clear", "sunny")))
        if rainy > len(descriptions) / 2:
            summary = "sebagian besar titik pantauan Jabodetabek diprakirakan hujan"
        elif clear > len(descriptions) / 2:
            summary = "sebagian besar titik pantauan Jabodetabek diprakirakan cerah"
        elif rainy:
            summary = "cuaca Jabodetabek bervariasi, dengan potensi hujan di beberapa wilayah"
        elif clear:
            summary = "cuaca Jabodetabek cenderung cerah dan berawan"
        else:
            summary = "cuaca Jabodetabek cenderung berawan"
        cache["weather"] = {"saved_at": time.time(), "summary": summary, "samples": descriptions}
        self._smart_save_cache(cache)
        return summary

    def _smart_anime_title(self):
        query = "query { Page(page: 1, perPage: 8) { media(type: ANIME, status: NOT_YET_RELEASED, sort: POPULARITY_DESC) { title { romaji english } seasonYear } } }"
        try:
            r = requests.post(self.SMART_ANILIST_URL, json={"query": query}, timeout=15,
                              headers={"User-Agent": "AnimeLoversV3/1.3.6"})
            r.raise_for_status()
            media = (r.json().get("data") or {}).get("Page", {}).get("media") or []
            if media:
                title_data = media[0].get("title") or {}
                return title_data.get("english") or title_data.get("romaji") or "anime baru"
        except Exception:
            pass
        return "anime baru"

    def smart_context_message(self):
        weather = self._smart_bmkg_summary()
        anime = self._smart_anime_title()
        parts = []
        if weather:
            parts.append(random.choice([
                f"Info cuaca dari BMKG: {weather}. Tetap semangat, minna!",
                f"Salam untuk anime enjoyer Jabodetabek! {weather.capitalize()}, jaga kondisi saat beraktivitas ya.",
                f"Cuaca Jabodetabek hari ini: {weather}. Semoga hari kalian tetap menyenangkan!",
            ]))
        if anime != "anime baru":
            parts.append(random.choice([
                f"Sambil menunggu judul mendatang seperti {anime}, semoga hari kalian penuh good vibes!",
                f"Anime yang akan datang makin menarik, salah satunya {anime}. Ganbatte, minna!",
            ]))
        if not parts:
            return random.choice(self.PUBLIC_CHAT_SENTENCES)
        return " ".join(parts) + " Sumber cuaca: BMKG."

    def send_smart_context_chat(self, channel=1):
        state = self._load_json(self.STATE_FILE, {})
        next_at = float(state.get("smart_context_chat_next_at") or 0)
        if time.time() < next_at:
            self.log("warn", f"Smart Context masih cooldown {int(next_at - time.time())} detik.")
            return False, None
        message = self.smart_context_message()
        ok, data = self.send_public_chat(message, channel=channel)
        if ok:
            state["smart_context_chat_next_at"] = time.time() + 1800
            self._save_json(self.STATE_FILE, state)
        return ok, data

    # ---------- public chat ----------
    def public_chats(self, channel=1, limit=30, before_id=None, since_id=None):
        q = f"?channel={channel}&limit={limit}"
        if before_id:
            q += f"&before_id={before_id}"
        if since_id:
            q += f"&since_id={since_id}"
        st, d = self.request("GET", "/public-chats" + q, auth=True)
        if st == 200 and isinstance(d, dict) and d.get("success"):
            return d.get("data") or []
        self.log("warn", f"public-chats gagal ({st})")
        return []

    def send_public_chat(self, text, channel=1, parent_id=None):
        body = {"chat": text, "channel": channel}
        if parent_id:
            body["parent_id"] = parent_id
        st, d = self.request("POST", "/public-chats", body, auth=True)
        ok = st == 200 and isinstance(d, dict) and d.get("success")
        if ok:
            self.log("success", f"Chat publik terkirim: '{text}'")
        else:
            self.log("warn", f"Chat publik gagal ({st}): {str(d)[:140]}")
        return ok, d

    def chat_giveaways(self, pages=3):
        """Incremental chat scanner using since_id for speed."""
        found = []
        seen_msg_ids = set()
        state = self._load_json(self.STATE_FILE, {})
        last_ids = state.get("chat_last_msg_id") or {}
        new_last_ids = dict(last_ids)

        for channel in (1, 2):
            key = str(channel)
            since_id = last_ids.get(key)
            max_id = since_id or 0

            if since_id is not None:
                msgs = self.public_chats(channel=channel, limit=50, since_id=since_id)
                for m in msgs or []:
                    mid = m.get("id")
                    if mid in seen_msg_ids:
                        continue
                    seen_msg_ids.add(mid)
                    if isinstance(mid, int) and mid > max_id:
                        max_id = mid
                    g = m.get("giveaway")
                    if isinstance(g, dict):
                        found.append(g)
            else:
                before = None
                for _ in range(pages):
                    msgs = self.public_chats(channel=channel, limit=50, before_id=before)
                    if not msgs:
                        break
                    for m in msgs:
                        mid = m.get("id")
                        if mid in seen_msg_ids:
                            continue
                        seen_msg_ids.add(mid)
                        if isinstance(mid, int) and mid > max_id:
                            max_id = mid
                        g = m.get("giveaway")
                        if isinstance(g, dict):
                            found.append(g)
                    ids = [m.get("id") for m in msgs if isinstance(m.get("id"), int)]
                    before = min(ids) if ids else None
                    if not before:
                        break

            new_last_ids[key] = max_id

        self._update_state(chat_last_msg_id=new_last_ids)
        return found

    def _silent_exp_episode(self, item):
        """Silent EXP for episode_comment: ref = kalimat penuh dari pool (natural).
        Proven works: server accepts full sentence as ref_id."""
        text = self._anti_spam_text("episode_comment", self.COMMENT_EPISODE_SENTENCES)
        ref = text  # kalimat penuh
        exp = self.leveling_exp("episode_comment", ref)
        if exp.get("applied"):
            return exp, ref, text
        # Fallback: al-random (proven from test.py, infinite pool via random)
        alt_ref = f"al-{random.randint(100000, 999999)}-{random.randint(1000, 9999)}"
        exp = self.leveling_exp("episode_comment", alt_ref)
        return exp, alt_ref, text



    def comment_episodes(self, max_comments=3, post_type=2):
        """Silent EXP first (no real comment), fallback to real comment only if silent fails."""
        st = self._load_json(self.STATE_FILE, {})
        next_at = float(st.get("comment_next_at") or 0)
        if time.time() < next_at:
            self.log("warn", f"Rate limit komentar, retry {int(next_at - time.time())}s")
            return 0
        done = 0
        for _ in range(max_comments):
            item = self.next_episode_item()
            if not item or not item.get("id"):
                self.log("warn", "Episode tidak tersedia di katalog.")
                break
            exp, ref_used, comment_text = self._silent_exp_episode(item)
            if exp.get("applied"):
                done += 1
                tag = "sentence" if ref_used == comment_text else "al-random"
                self.log("success", f"Episode #{item['id']} EXP (silent/{tag}): +{exp.get('delta')} -> {exp.get('total_exp_after')}")
                time.sleep(1)
                continue
            reason = exp.get("reason") or (exp.get("error") or {}).get("code") or "unknown"
            if reason in ("daily_limit", "cooldown"):
                self.log("info", f"Episode #{item['id']} EXP blocked: {reason}", dedup_key=f"ep_block_{reason}", dedup_window=3600)
                break
            self.log("info", f"Episode #{item['id']} silent gagal ({reason}), fallback ke komentar real", dedup_key="ep_fallback", dedup_window=600)
            code, d = self.request("POST", "/komentar", {"post_id": str(item.get("url") or item["id"]), "post_type": post_type, "komentar": comment_text}, auth=True)
            if code == 200 and isinstance(d, dict) and d.get("success"):
                exp = self.leveling_exp("episode_comment", item["ref"])
                if exp.get("applied"):
                    done += 1
                    self.log("success", f"Komentar episode #{item['id']}: +{exp.get('delta')} EXP")
                else:
                    self.log("warn", f"Komentar episode #{item['id']} terkirim tapi EXP tetap gagal")
            elif code == 429:
                self._note_comment_retry(d)
                break
            else:
                self.log("warn", f"Komentar episode #{item['id']} gagal ({code}): {str(d)[:120]}")
                break
            time.sleep(1)
        return done

    def _comment_rate_wait(self):
        st = self._load_json(self.STATE_FILE, {})
        return max(0.0, float(st.get("comment_next_at") or 0) - time.time())

    def _note_comment_retry(self, d, delay=600):
        details = (((d or {}).get("error") or {}).get("details") or {}) if isinstance(d, dict) else {}
        wait = int(details.get("retry_after") or delay)
        st = self._load_json(self.STATE_FILE, {})
        st["comment_next_at"] = time.time() + wait
        self._save_json(self.STATE_FILE, st)
        self.log("warn", f"Rate limit komentar, retry {wait}s")
        return wait

    def _current_time_context(self):
        from datetime import datetime
        try:
            from zoneinfo import ZoneInfo
            now = datetime.now(ZoneInfo("Asia/Jakarta"))
        except Exception:
            from datetime import timezone, timedelta
            now = datetime.now(timezone(timedelta(hours=7)))
        hour = now.hour
        if 4 <= hour < 11:
            return "pagi", "Selamat pagi, semoga aktivitas hari ini berjalan lancar."
        if 11 <= hour < 15:
            return "siang", "Selamat siang, semoga tetap semangat menjalani aktivitas."
        if 15 <= hour < 18:
            return "sore", "Selamat sore, semoga harimu berjalan menyenangkan."
        return "malam", "Selamat malam, semoga malam ini terasa tenang dan menyenangkan."

    # ============================ Anti-spam text (v2 — weighted categories) ============================

    def _category_weights(self, category):
        """Ambil bobot kategori untuk konteks pesan tertentu (override opsional)."""
        override = getattr(self, "CATEGORY_WEIGHTS_OVERRIDE", {}).get(category)
        if override:
            return override
        return self.CATEGORY_WEIGHTS_DEFAULT

    def _anti_spam_text(self, category, candidates):
        if not hasattr(self, "_last_sent_by_category"):
            self._last_sent_by_category = {}
        if not hasattr(self, "_last_category_by_type"):
            self._last_category_by_type = {}

        period, greeting = self._current_time_context()

        time_markers = (
            "pagi", "ohayou", "good morning", "siang", "good afternoon",
            "sore", "senja", "malam", "konbanwa", "good evening",
            "morning", "afternoon", "evening", "night",
        )

        # 1) Weighted random category + anti-repeat kategori berturut-turut
        weights = self._category_weights(category)
        names = list(weights.keys())
        w = [weights[n] for n in names]

        last_cat = self._last_category_by_type.get(category)
        if last_cat and len(names) > 1:
            adj = [0 if n == last_cat else weight for n, weight in zip(names, w)]
            if sum(adj) > 0:
                w = adj

        picked = random.choices(names, weights=w, k=1)[0]
        self._last_category_by_type[category] = picked

        # 2) Ambil pool sesuai kategori
        if picked == "positive":
            pool = list(candidates)
        else:
            pool = list(getattr(self, f"SENTENCES_{picked.upper()}", []))
            if not pool:
                pool = list(candidates)

        # 3) Filter kalimat yang nyebut waktu salah
        neutral = [c for c in pool if not any(m in c.lower() for m in time_markers)]
        pool = neutral if neutral else pool

        # 4) Sisipkan sapaan waktu untuk kategori yg cocok
        if picked in ("positive", "situational", "mixed_lang"):
            pool.append(greeting)

        # 5) Anti-repeat kalimat terakhir di kategori ini
        last_sent = self._last_sent_by_category.get(category)
        avail = [c for c in pool if c != last_sent] or pool
        if not avail:
            return greeting

        text = random.choice(avail)
        self._last_sent_by_category[category] = text

        # 6) Emoji 25% — sesuai nada kategori
        if random.random() < 0.25:
            emoji_key = self.EMOJI_BY_CATEGORY.get(picked, "EMOJIS")
            emoji_pool = getattr(self, emoji_key, self.EMOJIS)
            text += " " + random.choice(emoji_pool)

        return text

    def comment_timeline_posts(self, max_comments=3, post_type=1, pages=2):
        rules = getattr(self, "_last_rules", None) or {}
        rq = rules.get("timeline_comment") or {}
        lim = rq.get("daily_limit") or 0
        if lim and int(rq.get("used_today") or 0) >= int(lim):
            self.log("info", f"Komentar timeline: kuota harian habis ({rq.get('used_today')}/{lim}), skip.", dedup_key="tl_comment_quota2", dedup_window=3600)
            return 0
        tl_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
        next_at = float(tl_state.get("timeline_comment_next_at") or 0)
        if time.time() < next_at:
            remain = max(1, int(next_at - time.time()))
            self.log("info", f"Komentar timeline cooldown, sisa {remain}s.", dedup_key="tl_comment_cd", dedup_window=30)
            return 0
        if self._timeline_action_blocked("comment"):
            return 0
        done = 0
        for it in self.timeline_feed(pages=pages):
            if done >= max_comments:
                break
            if it.get("is_mine"):
                continue
            pid = it.get("id")
            if pid is None:
                continue
            tl_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
            commented_posts = set(str(x) for x in (tl_state.get("timeline_commented_posts") or []))
            if str(pid) in commented_posts:
                continue
            st, d, text = self.timeline_comment(pid, post_type=post_type)
            ok = st in (200, 201) and isinstance(d, dict) and d.get("success")
            if ok:
                commented_posts.add(str(pid))
                tl_state["timeline_commented_posts"] = sorted(commented_posts)[-500:]
                tl_state["timeline_comment_next_at"] = time.time() + 60  # jeda 1 menit (sesuai UI)
                self._save_json(self.TIMELINE_REACT_STATE_FILE, tl_state)
                done += 1
                self.log("success", f"Komentar timeline #{pid}: '{text}' (HTTP {st})")
                break  # 1 komentar per cooldown 60s
            elif st == 429 or (isinstance(d, dict) and (d.get("error") or {}).get("code") in ("COOLDOWN", "RATE_LIMIT", "DAILY_LIMIT")):
                details = ((d.get("error") or {}).get("details") or {}) if isinstance(d, dict) else {}
                wait = int(details.get("retry_after") or 60)
                tl_state["timeline_comment_next_at"] = time.time() + wait
                self._save_json(self.TIMELINE_REACT_STATE_FILE, tl_state)
                self.log("warn", f"Komentar timeline rate limit/cooldown, retry {wait}s (HTTP {st})")
                break
            else:
                self.log("warn", f"Komentar timeline #{pid} gagal ({st}): {str(d)[:120]}")
                break
        return done


    def _make_ref(self, usecase):
        if usecase == "public_chat":
            words = random.sample(self.CHAT_WORDS, random.choice([1, 2]))
            return " ".join(words)
        ref = self.next_episode_ref()
        if ref:
            return ref
        if usecase == "episode_comment":
            return f"al-{random.randint(100000, 999999)}-{random.randint(1000, 9999)}"
        return str(random.randint(100000, 9999999))

    def inject_exp_once(self):
        print(f"\n{Fore.CYAN}[ Manual EXP Inject - semua usecase ]{Style.RESET_ALL}")
        episode_ref = self.next_episode_ref()
        for usecase, cd, needs_ref, label in self.FARM_USECASES:
            if usecase == "public_chat":
                ref = self._make_ref(usecase)
            else:
                ref = episode_ref or self._make_ref(usecase)
            d = self.leveling_exp(usecase, ref)
            if d.get("applied"):
                self.log("success", f"{label}: +{d.get('delta')} EXP -> total {d.get('total_exp_after')} (Lv {d.get('level_before')}->{d.get('level_after')})")
            elif d.get("http_status") == 401:
                self.log("error", "Access token expired / tidak valid. Login ulang pakai id_token baru.")
                return
            else:
                reason = d.get("reason") or d.get("error")
                extra = f", retry {d.get('retry_in')}s" if d.get("retry_in") else ""
                self.log("warn", f"{label}: tidak dapat EXP ({reason}{extra})")
        claimed = self.claim_ready_quests()
        if claimed:
            self.log("info", f"{len(claimed)} quest diklaim.")
        self.display_leveling()

    def probe_payment(self):
        print(f"\n{Fore.CYAN}[ Payment Probe ]{Style.RESET_ALL}")
        self.show_products()
        pk = input(f"{Fore.WHITE}  > product (contoh vip_i_1bulan): ").strip() or "vip_i_1bulan"
        status, data = self.payment_request(pk)
        print(json.dumps(data, indent=2, ensure_ascii=False) if isinstance(data, (dict, list)) else data)

    def probe_iap(self):
        print(f"\n{Fore.CYAN}[ Google Play IAP Verify ]{Style.RESET_ALL}")
        pk = input(f"{Fore.WHITE}  > product_id: ").strip() or "vip_i_1bulan"
        token = input(f"{Fore.WHITE}  > purchase_token: ").strip()
        if not token:
            self.log("warn", "purchase_token kosong.")
            return
        status, data = self.payment_iap_verify(pk, token)
        print(json.dumps(data, indent=2, ensure_ascii=False) if isinstance(data, (dict, list)) else data)

    def social_burst(self):
        print(f"\n{Fore.MAGENTA}[ AKSI GABUNGAN ]{Style.RESET_ALL}")
        self.auto_checkin()
        claimed = self.claim_ready_quests()
        if claimed:
            self.log("info", f"{len(claimed)} quest diklaim.")
        self.inject_exp_once()
        self.react_timeline_posts(max_posts=5)
        self.comment_timeline_posts(max_comments=2)
        text = self._anti_spam_text("public_chat", self.PUBLIC_CHAT_SENTENCES)
        self.send_public_chat(text)
        self.claim_giveaways()
        self.display_leveling()

    @staticmethod
    def _next_utc_midnight():
        now = datetime.now(timezone.utc)
        nxt = now.replace(hour=0, minute=0, second=0, microsecond=0) + timedelta(days=1)
        return nxt.timestamp()

    def auto_burst_loop(self, giveaway_interval=1, react_batch=2, mode="all"):
        if mode not in ("all", "giveaway"):
            mode = "all"
        mode_label = "GIVEAWAY ONLY" if mode == "giveaway" else "ALL (EXP + Giveaway)"
        print(f"\n{Fore.MAGENTA}[ AUTO BURST LOOP - mode: {mode_label} ]{Style.RESET_ALL}")
        if mode == "giveaway":
            self.log("info", "Mode GIVEAWAY ONLY: hanya scan + claim giveaway. EXP/chat/komentar dilewati.")
        else:
            self.log("info", "Mode ALL: semua fitur + EXP + giveaway.")
        self.log("info", "Ctrl+C untuk stop.")

        next_at = {k: 0.0 for k in (
            "profile", "checkin", "quest", "watch_episode", "like_episode",
            "episode_comment", "public_chat", "timeline_react", "timeline_comment", "giveaway")}
        chat_channel = 1
        rules = {}
        last_level = None
        last_total = None
        last_stat = 0.0

        window_start = time.time()
        window_total_gifts = 0
        window_claimed_gifts = 0
        window_detected_gids = set()
        window_claimed_gids = set()
        window_log_interval = 1800

        while True:
            now = time.time()

            if mode == "all" and now >= next_at["profile"]:
                prof = self.leveling_profile()
                if prof:
                    rules = {r.get("action_key"): r for r in (prof.get("rules") or [])}
                    self._last_rules = rules
                    lvl, tot = prof.get("level"), prof.get("total_exp")
                    if last_level is not None and lvl != last_level:
                        self.log("success", f"LEVEL UP! {last_level} -> {lvl}")
                    elif last_total is not None and tot and tot > last_total:
                        self.log("info", f"EXP +{tot - last_total} -> {tot} (Lv {lvl})")
                    last_level, last_total = lvl, tot
                next_at["profile"] = now + 20

            def rule_of(key):
                return rules.get(key) or {}

            def quota_left(key):
                r = rule_of(key)
                lim = r.get("daily_limit") or 0
                return (not lim) or int(r.get("used_today") or 0) < int(lim)

            def server_cooldown(key, d=None, default=None):
                r = rule_of(key)
                cd = r.get("cooldown_seconds")
                if d and isinstance(d, dict):
                    err = d.get("error") or {}
                    if isinstance(err, dict) and err.get("code") == "COOLDOWN":
                        if d.get("retry_in"):
                            return int(d["retry_in"])
                    if isinstance(err, dict) and err.get("details"):
                        det = err.get("details") or {}
                        if isinstance(det, dict) and det.get("retry_after"):
                            return int(det["retry_after"])
                return int(cd) if cd else (default if default is not None else 30)

            # 1. Check-in harian
            if mode == "all" and now >= next_at["checkin"]:
                cs = self.leveling_checkin_status()
                if cs and not cs.get("claimed_today"):
                    res = self.leveling_checkin_claim()
                    if res and res.get("applied"):
                        self.log("success", f"Check-in: +{res.get('delta')} EXP, streak {res.get('streak')}, VIP +{res.get('vip_days', 0)} hari")
                    next_at["checkin"] = now + 60
                else:
                    next_at["checkin"] = now + 600

            # 2. Quest siap diklaim
            if mode == "all" and now >= next_at["quest"]:
                claimed = self.claim_ready_quests(quiet=True)
                if claimed:
                    self.log("success", f"{len(claimed)} quest diklaim.")
                next_at["quest"] = now + 15

            # 3. EXP usecase server (watch / like)
            for usecase in (() if mode == "giveaway" else ("watch_episode", "like_episode")):
                if now < next_at[usecase]:
                    continue
                if not quota_left(usecase):
                    continue
                if usecase == "watch_episode":
                    item = self.next_episode_item()
                    ref = item["ref"] if item else None
                else:
                    item = self.next_episode_item()
                    ref = item["ref"] if item else None
                d = self.leveling_exp(usecase, ref)
                if d.get("applied"):
                    self.log("success", f"{usecase}: +{d.get('delta')} EXP -> {d.get('total_exp_after')} (Lv {d.get('level_after')})")
                    next_at[usecase] = now + server_cooldown(usecase, d)
                elif d.get("http_status") == 401:
                    self.log("error", "Access token expired. Login ulang pakai id_token baru.")
                    return
                else:
                    reason = d.get("reason") or (d.get("error") or {}).get("code")
                    if reason == "daily_limit":
                        next_at[usecase] = self._next_utc_midnight()
                        self.log("info", f"{usecase}: kuota harian habis, lanjut 00:00 UTC")
                    elif reason == "cooldown":
                        next_at[usecase] = now + int(d.get("retry_in") or server_cooldown(usecase)) + 1
                    else:
                        self.log("warn", f"{usecase}: {reason}")
                        next_at[usecase] = now + 30

            # 4. Komentar episode — silent EXP first, fallback real comment
            if mode == "all" and now >= next_at["episode_comment"] and quota_left("komentar_create"):
                wait = self._comment_rate_wait()
                if wait > 0:
                    next_at["episode_comment"] = now + wait + 1
                else:
                    item = self.next_episode_item()
                    if item and item.get("id"):
                        exp, ref_used, comment_text = self._silent_exp_episode(item)
                        if exp.get("applied"):
                            tag = "sentence" if ref_used == comment_text else "al-random"
                            self.log("success", f"Episode #{item['id']} EXP (silent/{tag}): +{exp.get('delta')} -> {exp.get('total_exp_after')}")
                            next_at["episode_comment"] = now + server_cooldown("komentar_create", exp)
                        else:
                            reason = exp.get("reason") or (exp.get("error") or {}).get("code") or "unknown"
                            if reason in ("daily_limit", "cooldown"):
                                retry_in = exp.get("retry_in")
                                next_at["episode_comment"] = (self._next_utc_midnight() if reason == "daily_limit"
                                                              else now + int(retry_in or 1200) + 1)
                                self.log("info", f"Episode #{item['id']} EXP blocked: {reason} (no fallback)", dedup_key=f"ep_block_{reason}", dedup_window=3600)
                            elif not quota_left("komentar_create"):
                                self.log("info", "komentar_create quota habis, skip fallback", dedup_key="komen_q_habis", dedup_window=3600)
                                next_at["episode_comment"] = now + 60
                            else:
                                self.log("info", f"Episode #{item['id']} silent gagal ({reason}), fallback ke komentar real", dedup_key="ep_fallback", dedup_window=600)
                                code, d = self.request("POST", "/komentar", {"post_id": str(item.get("url") or item["id"]), "post_type": 2, "komentar": comment_text}, auth=True)
                                if code == 200 and isinstance(d, dict) and d.get("success"):
                                    self.log("success", f"Komentar episode #{item['id']}: '{comment_text}'")
                                    exp = self.leveling_exp("episode_comment", item["ref"])
                                    if exp.get("applied"):
                                        self.log("success", f"episode_comment: +{exp.get('delta')} EXP")
                                    next_at["episode_comment"] = now + server_cooldown("komentar_create", exp)
                                elif code == 429:
                                    next_at["episode_comment"] = now + self._note_comment_retry(d, 600) + 1
                                else:
                                    self.log("warn", f"Komentar episode gagal ({code}): {str(d)[:120]}")
                                    next_at["episode_comment"] = now + 30

            # 5. Chat publik — SILENT (skip send_public_chat, langsung leveling_exp)
            if mode == "all" and now >= next_at["public_chat"] and quota_left("public_chat_message"):
                exp = self.leveling_exp("public_chat")
                if exp.get("applied"):
                    self.log("success", f"Public chat EXP (silent): +{exp.get('delta')} -> {exp.get('total_exp_after')}")
                    next_at["public_chat"] = now + server_cooldown("public_chat_message", exp)
                else:
                    reason = exp.get("reason") or (exp.get("error") or {}).get("code") or "unknown"
                    if reason == "daily_limit":
                        next_at["public_chat"] = self._next_utc_midnight()
                        self.log("info", "public_chat: kuota harian habis, lanjut 00:00 UTC")
                    elif reason == "cooldown":
                        next_at["public_chat"] = now + int(exp.get("retry_in") or server_cooldown("public_chat_message")) + 1
                    else:
                        # Fallback ke chat real jika server ubah aturan di masa depan
                        self.log("warn", f"public_chat silent gagal ({reason}), fallback ke chat real")
                        text = self._anti_spam_text("public_chat", self.PUBLIC_CHAT_SENTENCES)
                        ok, d = self.send_public_chat(text, channel=chat_channel)
                        chat_channel = 2 if chat_channel == 1 else 1
                        if ok:
                            exp2 = self.leveling_exp("public_chat")
                            next_at["public_chat"] = now + server_cooldown("public_chat_message", exp2)
                        else:
                            next_at["public_chat"] = now + 30

            # 6. Reaksi timeline
            if mode == "all" and now >= next_at["timeline_react"]:
                if not quota_left("timeline_react"):
                    r = rule_of("timeline_react")
                    self.log("info", f"Reaksi timeline: kuota harian habis ({r.get('used_today')}/{r.get('daily_limit')}), tunggu reset.", dedup_key="tl_react_quota", dedup_window=3600)
                    next_at["timeline_react"] = now + 60
                elif now < self.timeline_react_blocked_until:
                    next_at["timeline_react"] = self.timeline_react_blocked_until
                else:
                    done = self.react_timeline_posts(max_posts=react_batch, kind=1, pages=1)
                    r = rule_of("timeline_react")
                    used = int(r.get("used_today") or 0)
                    lim = int(r.get("daily_limit") or 0)
                    if lim and used >= lim - 2:
                        next_at["profile"] = 0  # force profile refresh biar rules sinkron
                    next_at["timeline_react"] = max(time.time() + (0.5 if done else 10), self.timeline_react_blocked_until)

            # 7. Komentar timeline (endpoint /timeline/posts/{pid}/comments, HTTP 201)
            if mode == "all" and now >= next_at["timeline_comment"]:
                if not quota_left("timeline_comment"):
                    r = rule_of("timeline_comment")
                    self.log("info", f"Komentar timeline: kuota harian habis ({r.get('used_today')}/{r.get('daily_limit')}), tunggu reset.", dedup_key="tl_comment_quota", dedup_window=3600)
                    next_at["timeline_comment"] = now + 60
                else:
                    done = self.comment_timeline_posts(max_comments=1, pages=1)
                    tl_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
                    next_cd = float(tl_state.get("timeline_comment_next_at") or 0)
                    next_at["timeline_comment"] = max(time.time() + (60 if done else 10), next_cd)

            # 8. Giveaway aktif
            if now >= next_at["giveaway"]:
                processed, seen_set, newly_claimed_set = self.claim_giveaways(pages=1)
                window_detected_gids.update(str(x) for x in seen_set)
                window_claimed_gids.update(str(x) for x in newly_claimed_set)
                next_at["giveaway"] = now + giveaway_interval

            # Log scan gift setiap 30 menit (UNIK by gid, dedup antar cycle)
            if now - window_start >= window_log_interval:
                self.log("info", f"total gift unik : {len(window_detected_gids)} -- berdasarkan scan 30 menit")
                self.log("info", f"claimed unik : {len(window_claimed_gids)} -- yang berhasil di claim selama scan")
                window_start = now
                window_detected_gids.clear()
                window_claimed_gids.clear()

            if now - last_stat >= 60:
                soon = min(next_at.values())
                wait = max(0, int(soon - now))
                self.log("info", f"Status Lv {last_level} EXP {last_total} | aksi berikutnya {wait}s")
                last_stat = now

            time.sleep(min(1.0, max(0.05, min(next_at.values()) - time.time())))

    # ============================ CLEAN UP ============================

    def _get_my_uid(self):
        if isinstance(self.user, dict):
            uid = self.user.get("id") or self.user.get("user_id") or self.user.get("uid")
            if uid:
                return str(uid)
        p = self.profile()
        if isinstance(p, dict):
            uid = p.get("id") or p.get("user_id") or p.get("uid")
            if uid:
                return str(uid)
        return None

    def cleanup_episode_comments(self, uid):
        """Hapus semua komentar episode milik sendiri (post_type=2, post_id al-...)."""
        print(f"\n[1/3] Hapus komentar episode (UID {uid})...")
        all_items, page = [], 1
        while True:
            st, d = self.request("GET", f"/users/{uid}/komentar?page={page}&limit=50", auth=True)
            if st != 200 or not isinstance(d, dict) or not d.get("success"):
                print(f"  fetch page {page} gagal ({st})")
                break
            items = d.get("data") or []
            if not items:
                break
            all_items.extend(items)
            total_pages = (d.get("meta") or {}).get("total_pages") or 1
            if page >= total_pages:
                break
            page += 1
            time.sleep(0.2)

        targets = [
            c for c in all_items
            if c.get("post_type") == 2 and str(c.get("post_id", "")).startswith("al-")
        ]
        print(f"  Total komentar di profile: {len(all_items)}, komentar episode: {len(targets)}")
        deleted = 0
        for i, c in enumerate(targets, 1):
            cid = c.get("id")
            st, d = self.request("DELETE", f"/komentar/{cid}", auth=True)
            ok = st == 200 and isinstance(d, dict) and d.get("success")
            if not ok:
                st, d = self.request("POST", "/komentar/delete", {"id": cid}, auth=True)
                ok = st == 200 and isinstance(d, dict) and d.get("success")
            if ok:
                deleted += 1
            if i % 10 == 0 or i == len(targets):
                print(f"  [{i}/{len(targets)}] terhapus={deleted}")
            time.sleep(0.3)
        print(f"  ✅ Komentar episode terhapus: {deleted}/{len(targets)}")
        return deleted

    def cleanup_timeline_comments(self, uid):
        """Hapus komentar timeline:
        a) garbage di /komentar (post_type != 2 / numeric post_id)
        b) komentar asli di /timeline/posts/{pid}/comments milik UID sendiri
        """
        print(f"\n[2/3] Hapus komentar timeline (UID {uid})...")

        # --- Part A: bersihkan garbage di /komentar ---
        all_items, page = [], 1
        while True:
            st, d = self.request("GET", f"/users/{uid}/komentar?page={page}&limit=50", auth=True)
            if st != 200 or not isinstance(d, dict) or not d.get("success"):
                break
            items = d.get("data") or []
            if not items:
                break
            all_items.extend(items)
            total_pages = (d.get("meta") or {}).get("total_pages") or 1
            if page >= total_pages:
                break
            page += 1
            time.sleep(0.2)

        garbage = [
            c for c in all_items
            if not (c.get("post_type") == 2 and str(c.get("post_id", "")).startswith("al-"))
        ]
        deleted_a = 0
        if garbage:
            print(f"  Sisa komentar salah target di /komentar: {len(garbage)}")
            for i, c in enumerate(garbage, 1):
                cid = c.get("id")
                st, d = self.request("DELETE", f"/komentar/{cid}", auth=True)
                ok = st == 200 and isinstance(d, dict) and d.get("success")
                if not ok:
                    st, d = self.request("POST", "/komentar/delete", {"id": cid}, auth=True)
                    ok = st == 200 and isinstance(d, dict) and d.get("success")
                if ok:
                    deleted_a += 1
                time.sleep(0.3)
            print(f"  Bersih /komentar garbage: {deleted_a}/{len(garbage)}")
        else:
            print("  Tidak ada garbage di /komentar.")

        # --- Part B: komentar di /timeline/posts/{pid}/comments ---
        # Kumpulkan post_id dari feed + state timeline_commented_posts
        post_ids = set()
        for it in self.timeline_feed(pages=5):
            pid = it.get("id")
            if pid is not None:
                post_ids.add(str(pid))
        tl_state = self._load_json(self.TIMELINE_REACT_STATE_FILE, {}) or {}
        for pid in (tl_state.get("timeline_commented_posts") or []):
            post_ids.add(str(pid))
        print(f"  Post timeline yang akan dicek: {len(post_ids)}")

        my_tl_comments = []
        for pid in post_ids:
            st, d = self.request("GET", f"/timeline/posts/{pid}/comments", auth=True)
            if st != 200 or not isinstance(d, dict) or not d.get("success"):
                continue
            items = ((d.get("data") or {}).get("items") or [])
            for c in items:
                if str(c.get("uid")) == str(uid):
                    my_tl_comments.append((pid, c.get("id"), c.get("post_id")))
            time.sleep(0.15)

        print(f"  Komentar timeline milik sendiri: {len(my_tl_comments)}")
        deleted_b = 0
        if my_tl_comments:
            # Kandidat endpoint delete (akan di-cache setelah pertama berhasil)
            candidates = [
                ("DELETE", "/timeline/posts/{pid}/comments/{cid}", None),
                ("DELETE", "/timeline/comments/{cid}", None),
                ("DELETE", "/komentar/{cid}", None),
                ("POST", "/timeline/posts/{pid}/comments/{cid}/delete", {}),
                ("POST", "/timeline/comments/{cid}/delete", {}),
                ("POST", "/timeline/comments/delete", {"id": "{cid}"}),
                ("POST", "/timeline/posts/{pid}/comments/delete", {"id": "{cid}"}),
            ]
            working = None
            for i, (pid, cid, parent_pid) in enumerate(my_tl_comments, 1):
                used_pid = parent_pid if parent_pid else pid
                ok = False
                if working:
                    method, path_tpl, body_tpl = working
                    path = path_tpl.format(pid=used_pid, cid=cid)
                    body = None
                    if isinstance(body_tpl, dict):
                        body = {k: (v.format(pid=used_pid, cid=cid) if isinstance(v, str) else v) for k, v in body_tpl.items()}
                    st, d = self.request(method, path, body, auth=True)
                    ok = st in (200, 201, 204) and (not isinstance(d, dict) or d.get("success") is not False)
                else:
                    for method, path_tpl, body_tpl in candidates:
                        path = path_tpl.format(pid=used_pid, cid=cid)
                        body = None
                        if isinstance(body_tpl, dict):
                            body = {k: (v.format(pid=used_pid, cid=cid) if isinstance(v, str) else v) for k, v in body_tpl.items()}
                        try:
                            st, d = self.request(method, path, body, auth=True)
                            if st in (200, 201, 204) and (not isinstance(d, dict) or d.get("success") is not False):
                                working = (method, path_tpl, body_tpl)
                                print(f"  ✅ Endpoint delete timeline comment: {method} {path_tpl}")
                                ok = True
                                break
                        except Exception:
                            continue
                if ok:
                    deleted_b += 1
                    if i % 10 == 0 or i == len(my_tl_comments):
                        print(f"  [{i}/{len(my_tl_comments)}] terhapus={deleted_b}")
                else:
                    if i == 1:
                        print("  ❌ Semua kandidat endpoint delete gagal di komentar pertama.")
                        break
                time.sleep(0.3)

            if working:
                # Kosongkan list commented_posts di state
                tl_state["timeline_commented_posts"] = []
                self._save_json(self.TIMELINE_REACT_STATE_FILE, tl_state)

        print(f"  ✅ Komentar timeline terhapus: {deleted_a + deleted_b} (garbage={deleted_a}, timeline={deleted_b})")
        return deleted_a + deleted_b

    def cleanup_public_chats(self, uid):
        """Hapus semua public chat milik sendiri via /users/{uid}/public-chats paginated."""
        print(f"\n[3/3] Hapus chat publik (UID {uid})...")
        all_items, page = [], 1
        while True:
            st, d = self.request("GET", f"/users/{uid}/public-chats?page={page}&limit=50", auth=True)
            if st != 200 or not isinstance(d, dict) or not d.get("success"):
                break
            items = d.get("data") or []
            if not items:
                break
            all_items.extend(items)
            meta = d.get("meta") or {}
            total_pages = meta.get("total_pages") or meta.get("last_page") or 1
            if page >= total_pages:
                break
            page += 1
            time.sleep(0.2)

        # Dedupe by id
        seen, unique = set(), []
        for c in all_items:
            cid = c.get("id")
            if cid is None or cid in seen:
                continue
            seen.add(cid)
            unique.append(c)

        # Fallback: kalau endpoint user chats kosong/error, scan channel 1 & 2
        if not unique:
            print("  /users/{uid}/public-chats kosong/gagal, fallback scan channel 1 & 2...")
            for ch in (1, 2):
                before = None
                while True:
                    q = f"?channel={ch}&limit=50" + (f"&before_id={before}" if before else "")
                    st, d = self.request("GET", "/public-chats" + q, auth=True)
                    if st != 200 or not isinstance(d, dict) or not d.get("success"):
                        break
                    msgs = d.get("data") or []
                    if not msgs:
                        break
                    for m in msgs:
                        muid = m.get("uid") or (m.get("user") or {}).get("id")
                        if str(muid) == str(uid):
                            cid = m.get("id")
                            if cid not in seen:
                                seen.add(cid)
                                unique.append(m)
                    ids = [m.get("id") for m in msgs if isinstance(m.get("id"), int)]
                    if not ids:
                        break
                    before = min(ids)
                    time.sleep(0.15)

        print(f"  Total chat milik UID {uid}: {len(unique)}")
        deleted = 0
        for i, c in enumerate(unique, 1):
            cid = c.get("id")
            st, d = self.request("DELETE", f"/public-chats/{cid}", auth=True)
            ok = st == 200 and isinstance(d, dict) and d.get("success")
            if not ok:
                err = (d.get("error") or {}) if isinstance(d, dict) else {}
                if st == 404 or err.get("code") == "NOT_FOUND":
                    ok = True  # already deleted
            if ok:
                deleted += 1
            if i % 20 == 0 or i == len(unique):
                print(f"  [{i}/{len(unique)}] terhapus={deleted}")
            time.sleep(0.3)

        # Reset chat_last_msg_id agar scan incremental tidak lompat
        self._update_state(chat_last_msg_id={})
        print(f"  ✅ Chat publik terhapus: {deleted}/{len(unique)}")
        return deleted

    def cleanup_all(self, targets=None):
        """Jalankan CLEAN UP sesuai target: episode, timeline, chat (atau semua)."""
        if not self.access_token:
            self.load_cached_token()
        uid = self._get_my_uid()
        if not uid:
            self.log("error", "UID tidak ditemukan. Login dulu (menu 1).")
            return
        targets = targets or {"episode", "timeline", "chat"}
        print(f"\n{Fore.MAGENTA}=== CLEAN UP UID {uid} | target: {', '.join(sorted(targets))} ==={Style.RESET_ALL}")
        if "episode" in targets:
            self.cleanup_episode_comments(uid)
        if "timeline" in targets:
            self.cleanup_timeline_comments(uid)
        if "chat" in targets:
            self.cleanup_public_chats(uid)
        print(f"\n{Fore.GREEN}=== CLEAN UP SELESAI ==={Style.RESET_ALL}")

    def run(self):
        while True:
            print(f"\n{Fore.CYAN}Menu:")
            print(f"  {Fore.WHITE}1. Login / tampilkan akun")
            print(f"  {Fore.WHITE}2. Profil akun (refresh)")
            print(f"  {Fore.WHITE}3. Daftar produk VIP")
            print(f"  {Fore.WHITE}4. Request pembayaran QRIS (payment/request)")
            print(f"  {Fore.WHITE}5. Verifikasi Google Play IAP (payment/iap/verify)")
            print(f"  {Fore.WHITE}6. Info Level & EXP (server)")
            print(f"  {Fore.WHITE}7. Check-in harian (auto klaim)")
            print(f"  {Fore.WHITE}8. Klaim quest yang siap diambil")
            print(f"  {Fore.WHITE}9. Inject EXP sekali (4 usecase)")
            print(f"  {Fore.WHITE}10. Klaim giveaway VIP (status, timeline & chat)")
            print(f"  {Fore.WHITE}11. Reaksi like postingan timeline")
            print(f"  {Fore.WHITE}12. Komentar postingan timeline")
            print(f"  {Fore.WHITE}13. Kirim chat publik (1 pesan acak)")
            print(f"  {Fore.WHITE}14. Aksi gabungan (sekali)")
            print(f"  {Fore.WHITE}15. Komentar asli di episode anime (format judul,eps,season,waktu)")
            print(f"  {Fore.WHITE}16. AUTO BURST LOOP (semua fitur + EXP, cooldown server, max real-time)")
            print(f"  {Fore.WHITE}17. SMART CONTEXT (BMKG Jabodetabek + anime, kirim otomatis 1 pesan)")
            print(f"  {Fore.WHITE}18. CLEAN UP (hapus komentar episode, komentar timeline, chat publik)")
            print(f"  {Fore.WHITE}0. Keluar")
            choice = input(f"{Fore.YELLOW}Pilih: {Fore.WHITE}").strip()
            if choice == "0":
                break
            if choice == "1":
                if not self.id_token and not self.access_token:
                    self.id_token = input(f"{Fore.YELLOW}Google id_token (kosongkan kalau cuma tes): {Fore.WHITE}").strip() or None
                if self.access_token or self.login():
                    p = self.profile()
                    self.display_user(p or self.user)
            elif choice == "2":
                p = self.profile()
                self.display_user(p or self.user)
            elif choice == "3":
                self.show_products()
            elif choice == "4":
                self.probe_payment()
            elif choice == "5":
                self.probe_iap()
            elif choice == "6":
                self.display_leveling()
            elif choice == "7":
                res = self.auto_checkin()
                print(json.dumps(res, indent=2, ensure_ascii=False) if isinstance(res, (dict, list)) else res)
            elif choice == "8":
                claimed = self.claim_ready_quests()
                if not claimed:
                    self.log("info", "Tidak ada quest yang siap diklaim.")
            elif choice == "9":
                self.inject_exp_once()
            elif choice == "10":
                self.claim_giveaways()
            elif choice == "11":
                n = input(f"{Fore.WHITE}  > jumlah post (default 5): ").strip()
                kind = input(f"{Fore.WHITE}  > kind reaksi (default 1): ").strip()
                self.react_timeline_posts(max_posts=int(n) if n else 5, kind=int(kind) if kind else 1)
            elif choice == "12":
                n = input(f"{Fore.WHITE}  > jumlah komentar (default 2, max 3/10 menit): ").strip()
                self.comment_timeline_posts(max_comments=int(n) if n else 2)
            elif choice == "13":
                words = random.sample(self.CHAT_WORDS, random.choice([1, 2]))
                self.send_public_chat(" ".join(words))
            elif choice == "14":
                self.social_burst()
            elif choice == "15":
                n = input(f"{Fore.WHITE}  > jumlah komentar (default 1, max 3/10 menit): ").strip()
                self.comment_episodes(max_comments=int(n) if n else 1)
            elif choice == "16":
                print(f"\n{Fore.CYAN}  Mode auto loop:{Style.RESET_ALL}")
                print(f"    {Fore.WHITE}1. All           - semua fitur + EXP + giveaway")
                print(f"    {Fore.WHITE}2. Giveaway only - hanya scan + claim giveaway (tanpa EXP/chat/komentar)")
                mode_in = input(f"{Fore.YELLOW}  Pilih mode (default 1): {Fore.WHITE}").strip() or "1"
                mode = "giveaway" if mode_in == "2" else "all"
                try:
                    self.auto_burst_loop(giveaway_interval=1, mode=mode)
                except KeyboardInterrupt:
                    self.log("info", "Auto burst dihentikan.")
                    self.display_leveling()
            elif choice == "17":
                channel = input(f"{Fore.WHITE}  > channel (1/2, default 1): ").strip()
                self.send_smart_context_chat(channel=int(channel) if channel in ("1", "2") else 1)
            elif choice == "18":
                print(f"\n{Fore.CYAN}  Pilih target CLEAN UP:{Style.RESET_ALL}")
                print(f"    {Fore.WHITE}1. Semua (episode + timeline + chat publik)")
                print(f"    {Fore.WHITE}2. Komentar episode saja")
                print(f"    {Fore.WHITE}3. Komentar timeline saja")
                print(f"    {Fore.WHITE}4. Chat publik saja")
                t_in = input(f"{Fore.YELLOW}  Pilih (default 1): {Fore.WHITE}").strip() or "1"
                if t_in == "2":
                    self.cleanup_all({"episode"})
                elif t_in == "3":
                    self.cleanup_all({"timeline"})
                elif t_in == "4":
                    self.cleanup_all({"chat"})
                else:
                    self.cleanup_all({"episode", "timeline", "chat"})
            else:
                self.log("warn", "Pilihan tidak valid.")


def main():
    parser = argparse.ArgumentParser(description="Anime Lovers V3 1.3.6 - Encrypted API Client")
    parser.add_argument("--email", help="Email akun")
    parser.add_argument("--id-token", help="Google id_token untuk login")
    parser.add_argument("--access-token", help="access_token langsung (skip login)")
    parser.add_argument("--products", action="store_true", help="Tampilkan produk VIP")
    parser.add_argument("--leveling", action="store_true", help="Tampilkan info level & EXP server")
    parser.add_argument("--checkin", action="store_true", help="Klaim check-in harian")
    parser.add_argument("--quests", action="store_true", help="Klaim quest yang siap diambil")
    parser.add_argument("--once", action="store_true", help="Inject EXP sekali (4 usecase)")
    parser.add_argument("--catalog", action="store_true", help="Tampilkan ringkasan katalog anime")
    parser.add_argument("--refresh-catalog", action="store_true", help="Paksa ambil ulang katalog anime dari API")
    parser.add_argument("--no-token-cache", action="store_true", help="Jangan pakai access_token cache")
    parser.add_argument("--giveaway", action="store_true", help="Scan + klaim giveaway VIP sekali")
    parser.add_argument("--giveaway-interval", type=int, default=1, help="Jeda scan giveaway pada --burst-loop")
    parser.add_argument("--comment-timeline", type=int, metavar="N", help="Komentari N postingan timeline orang lain")
    parser.add_argument("--post-type", type=int, default=1, help="Nilai post_type untuk komentar timeline (default 1)")
    parser.add_argument("--react-timeline", type=int, metavar="N", help="Beri reaksi ke N postingan timeline orang lain")
    parser.add_argument("--react-kind", type=int, default=1, help="Jenis reaksi timeline (default 1)")
    parser.add_argument("--chat", metavar="TEXT", help="Kirim satu pesan ke chat publik")
    parser.add_argument("--smart-chat", action="store_true", help="Buat dan kirim satu pesan BMKG Jabodetabek + anime tanpa pratinjau")
    parser.add_argument("--burst", action="store_true", help="Aksi gabungan sekali jalan")
    parser.add_argument("--comment-episode", type=int, metavar="N", help="Komentar asli di N episode anime")
    parser.add_argument("--burst-loop", action="store_true", help="SATU-SATUNYA auto loop: semua fitur + EXP, cooldown server, max real-time")
    parser.add_argument("--cleanup", nargs="?", const="all", choices=("all", "episode", "timeline", "chat"), help="CLEAN UP: hapus komentar episode/timeline/chat publik (default: all)")
    parser.add_argument("--loop-mode", choices=("all", "giveaway"), default="all", help="Mode auto loop: all (semua fitur) / giveaway (hanya giveaway)")
    parser.add_argument("--verbose", "-v", action="store_true", help="Tampilkan TIMING logs (verbose, default off)")
    args = parser.parse_args()

    os.system("cls" if os.name == "nt" else "clear")
    bot = AnimeLoversVIP(args.email, args.id_token, args.access_token)
    bot.log_verbose = args.verbose
    bot.banner()

    if not args.access_token and not args.no_token_cache:
        bot.load_cached_token()

    cli_action = any((args.products, args.leveling, args.checkin, args.quests, args.once,
                      args.catalog, args.refresh_catalog, args.giveaway, args.comment_timeline,
                      args.react_timeline, args.chat, args.smart_chat, args.burst, args.comment_episode, args.burst_loop, args.cleanup))
    if args.email or cli_action:
        if not bot.email:
            bot.email = "gitzpubegm@gmail.com"
        if bot.access_token or bot.login():
            bot.display_user(bot.profile() or bot.user)
            if args.refresh_catalog:
                bot.catalog(refresh=True)
            if args.catalog:
                cat = bot.catalog()
                eps = cat.get("episodes") or {}
                print(f"{Fore.WHITE}Katalog: {len(cat.get('series') or [])} anime, {len(eps)} series sudah dipetakan episodenya{Style.RESET_ALL}")
            if args.products:
                bot.show_products()
            if args.checkin:
                res = bot.auto_checkin()
                print(json.dumps(res, indent=2, ensure_ascii=False) if isinstance(res, (dict, list)) else res)
            if args.quests:
                claimed = bot.claim_ready_quests()
                if not claimed:
                    bot.log("info", "Tidak ada quest yang siap diklaim.")
            if args.once:
                bot.inject_exp_once()
            if args.giveaway:
                bot.claim_giveaways()
            if args.comment_timeline:
                bot.comment_timeline_posts(max_comments=args.comment_timeline, post_type=args.post_type)
            if args.react_timeline:
                bot.react_timeline_posts(max_posts=args.react_timeline, kind=args.react_kind)
            if args.chat:
                bot.send_public_chat(args.chat)
            if args.smart_chat:
                bot.send_smart_context_chat(channel=1)
            if args.burst:
                bot.social_burst()
            if args.comment_episode:
                bot.comment_episodes(max_comments=args.comment_episode)
            if args.cleanup:
                if args.cleanup == "all":
                    bot.cleanup_all({"episode", "timeline", "chat"})
                else:
                    bot.cleanup_all({args.cleanup})
            if args.burst_loop:
                try:
                    bot.auto_burst_loop(args.giveaway_interval, mode=args.loop_mode)
                except KeyboardInterrupt:
                    bot.log("info", "Auto burst dihentikan.")
                    bot.display_leveling()
            if args.leveling:
                bot.display_leveling()
        else:
            return

    if not bot.access_token:
        bot.load_cached_token()
    default_email = bot.email or "gitzpubegm@gmail.com"
    emails_input = input(f"{Fore.YELLOW}Masukkan Email (kosongkan = {default_email}): {Fore.WHITE}").strip()
    if not emails_input:
        emails = [default_email]
    else:
        emails = [e.strip() if "@" in e else e.strip() + "@gmail.com" for e in emails_input.split(",") if e.strip()]
    for email in emails:
        bot = AnimeLoversVIP(email)
        bot.log_verbose = args.verbose
        bot.banner()
        print(f"\n{Fore.BLUE}Target: {email}{Style.RESET_ALL}")
        print(f"{Fore.BLUE}{'=' * 30}{Style.RESET_ALL}")
        if not bot.access_token:
            bot.load_cached_token()
            if bot.email and bot.email != email:
                bot.access_token = None
        if bot.access_token and bot.profile():
            bot.display_user(bot.user)
            bot.run()
            continue
        bot.id_token = input(f"{Fore.YELLOW}Google id_token (kosongkan kalau tidak ada): {Fore.WHITE}").strip() or None
        if bot.login():
            bot.display_user(bot.profile() or bot.user)
            bot.run()
        else:
            bot.log("warn", "Login gagal, lanjut ke target berikutnya.")


if __name__ == "__main__":
    main()