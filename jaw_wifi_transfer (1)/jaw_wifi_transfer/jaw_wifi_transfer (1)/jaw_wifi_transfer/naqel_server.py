#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
جَو (Jaw) - نقل الصور والفيديوهات والملفات لاسلكياً بين الجوال والآيباد واللابتوب (في كل الاتجاهات)
يعمل عبر الواي فاي المحلي بدون إنترنت، بدون سلك، وبدون بلوتوث.
"""

import http.server
import socketserver
import socket
import os
import sys
import json
import urllib.parse
import webbrowser
import subprocess
import platform
import threading
import time
import zlib
import struct
import mimetypes
from datetime import datetime

# ==============================================================================
# مولد رمز QR نقي بلغة بايثون (بدون أي مكتبات خارجية)
# ==============================================================================

class PureQR:
    EXP = [0] * 512
    LOG = [0] * 256
    _v = 1
    for _i in range(255):
        EXP[_i] = _v
        EXP[_i + 255] = _v
        LOG[_v] = _i
        _v <<= 1
        if _v & 0x100:
            _v ^= 0x11d

    VERSIONS_L = [
        (1, 26, 7, 19),
        (2, 44, 10, 34),
        (3, 70, 15, 55),
        (4, 100, 20, 80),
        (5, 134, 26, 108),
        (6, 172, 18, 136),
    ]

    ALIGNMENT_POS = {
        1: [], 2: [6, 18], 3: [6, 22], 4: [6, 26], 5: [6, 30], 6: [6, 34],
    }

    @classmethod
    def _gf_mul(cls, a, b):
        if a == 0 or b == 0:
            return 0
        return cls.EXP[cls.LOG[a] + cls.LOG[b]]

    @classmethod
    def _rs_gen_poly(cls, degree):
        g = [1]
        for i in range(degree):
            ng = [0] * (len(g) + 1)
            for j, c in enumerate(g):
                ng[j] ^= c
                ng[j + 1] ^= cls._gf_mul(c, cls.EXP[i])
            g = ng
        return g

    @classmethod
    def _rs_encode(cls, data, ec_len):
        gen = cls._rs_gen_poly(ec_len)
        res = list(data) + [0] * ec_len
        for i in range(len(data)):
            coef = res[i]
            if coef != 0:
                for j in range(1, len(gen)):
                    res[i + j] ^= cls._gf_mul(gen[j], coef)
        return res[len(data):]

    @classmethod
    def encode(cls, text):
        raw = text.encode('utf-8')
        ver_info = None
        for v in cls.VERSIONS_L:
            if 4 + 8 + len(raw) * 8 <= v[3] * 8:
                ver_info = v
                break
        if ver_info is None:
            raise ValueError("النص طويل جداً")

        ver, total_cw, ec_cw, data_cw = ver_info
        bits = []

        def add_bits(val, length):
            for i in range(length - 1, -1, -1):
                bits.append((val >> i) & 1)

        add_bits(0b0100, 4)
        add_bits(len(raw), 8)
        for b in raw:
            add_bits(b, 8)

        max_bits = data_cw * 8
        add_bits(0, min(4, max_bits - len(bits)))
        while len(bits) % 8 != 0:
            bits.append(0)
        pad_bytes = [0xEC, 0x11]
        idx = 0
        while len(bits) < max_bits:
            add_bits(pad_bytes[idx % 2], 8)
            idx += 1

        data_bytes = []
        for i in range(0, len(bits), 8):
            val = 0
            for j in range(8):
                val = (val << 1) | bits[i + j]
            data_bytes.append(val)

        if ver == 6:
            b1, b2 = data_bytes[:68], data_bytes[68:]
            e1, e2 = cls._rs_encode(b1, 18), cls._rs_encode(b2, 18)
            final_bytes = []
            for i in range(68):
                final_bytes.extend((b1[i], b2[i]))
            for i in range(18):
                final_bytes.extend((e1[i], e2[i]))
        else:
            final_bytes = data_bytes + cls._rs_encode(data_bytes, ec_cw)

        all_bits = []
        for b in final_bytes:
            for i in range(7, -1, -1):
                all_bits.append((b >> i) & 1)

        size = 17 + ver * 4
        matrix = [[None] * size for _ in range(size)]
        is_func = [[False] * size for _ in range(size)]

        def set_func(r, c, val):
            matrix[r][c] = val
            is_func[r][c] = True

        def place_finder(r0, c0):
            for dr in range(-1, 8):
                for dc in range(-1, 8):
                    r, c = r0 + dr, c0 + dc
                    if 0 <= r < size and 0 <= c < size:
                        if 0 <= dr <= 6 and 0 <= dc <= 6:
                            on = (dr in (0, 6) or dc in (0, 6) or (2 <= dr <= 4 and 2 <= dc <= 4))
                            set_func(r, c, 1 if on else 0)
                        else:
                            set_func(r, c, 0)

        place_finder(0, 0)
        place_finder(0, size - 7)
        place_finder(size - 7, 0)

        for r0 in cls.ALIGNMENT_POS[ver]:
            for c0 in cls.ALIGNMENT_POS[ver]:
                if is_func[r0][c0]:
                    continue
                for dr in range(-2, 3):
                    for dc in range(-2, 3):
                        on = (abs(dr) == 2 or abs(dc) == 2 or (dr == 0 and dc == 0))
                        set_func(r0 + dr, c0 + dc, 1 if on else 0)

        for i in range(8, size - 8):
            val = 1 if i % 2 == 0 else 0
            if not is_func[6][i]:
                set_func(6, i, val)
            if not is_func[i][6]:
                set_func(i, 6, val)

        set_func(size - 8, 8, 1)

        for i in range(9):
            if not is_func[8][i]:
                set_func(8, i, 0)
            if not is_func[i][8]:
                set_func(i, 8, 0)
        for i in range(size - 8, size):
            if not is_func[8][i]:
                set_func(8, i, 0)
        for i in range(size - 7, size):
            if not is_func[i][8]:
                set_func(i, 8, 0)

        bit_idx = 0
        up = True
        col = size - 1
        while col > 0:
            if col == 6:
                col -= 1
            rows = range(size - 1, -1, -1) if up else range(size)
            for r in rows:
                for c in (col, col - 1):
                    if not is_func[r][c]:
                        matrix[r][c] = all_bits[bit_idx] if bit_idx < len(all_bits) else 0
                        bit_idx += 1
            up = not up
            col -= 2

        best_matrix = None
        best_penalty = float('inf')

        def mask_cond(m, r, c):
            if m == 0: return (r + c) % 2 == 0
            if m == 1: return r % 2 == 0
            if m == 2: return c % 3 == 0
            if m == 3: return (r + c) % 3 == 0
            if m == 4: return ((r // 2) + (c // 3)) % 2 == 0
            if m == 5: return ((r * c) % 2) + ((r * c) % 3) == 0
            if m == 6: return (((r * c) % 2) + ((r * c) % 3)) % 2 == 0
            return (((r + c) % 2) + ((r * c) % 3)) % 2 == 0

        FORMAT_STRINGS = [
            0b111011111000100, 0b111001011110011, 0b111110110101010, 0b111100010011101,
            0b110011000101111, 0b110001100011000, 0b110110001000001, 0b110100101110110,
        ]

        for m in range(8):
            cand = [row[:] for row in matrix]
            for r in range(size):
                for c in range(size):
                    if not is_func[r][c] and mask_cond(m, r, c):
                        cand[r][c] ^= 1

            fmt = FORMAT_STRINGS[m]
            fmt_bits = [(fmt >> i) & 1 for i in range(14, -1, -1)]
            tl_coords_r = [(8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 7), (8, 8),
                           (7, 8), (5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (0, 8)]
            for idx_f, (rr, cc) in enumerate(tl_coords_r):
                cand[rr][cc] = fmt_bits[idx_f]
            for idx_f in range(7):
                cand[size - 1 - idx_f][8] = fmt_bits[idx_f]
            for idx_f in range(8):
                cand[8][size - 8 + idx_f] = fmt_bits[7 + idx_f]

            pen = 0
            for r in range(size):
                run = 1
                for c in range(1, size):
                    if cand[r][c] == cand[r][c - 1]:
                        run += 1
                    else:
                        if run >= 5: pen += 3 + (run - 5)
                        run = 1
                if run >= 5: pen += 3 + (run - 5)
            for c in range(size):
                run = 1
                for r in range(1, size):
                    if cand[r][c] == cand[r - 1][c]:
                        run += 1
                    else:
                        if run >= 5: pen += 3 + (run - 5)
                        run = 1
                if run >= 5: pen += 3 + (run - 5)
            for r in range(size - 1):
                for c in range(size - 1):
                    s = cand[r][c] + cand[r][c + 1] + cand[r + 1][c] + cand[r + 1][c + 1]
                    if s == 0 or s == 4:
                        pen += 3
            if pen < best_penalty:
                best_penalty = pen
                best_matrix = cand

        return best_matrix

    @classmethod
    def to_svg(cls, text, box_size=8, border=4):
        mat = cls.encode(text)
        n = len(mat)
        dim = (n + border * 2) * box_size
        rects = []
        for r in range(n):
            for c in range(n):
                if mat[r][c]:
                    x = (c + border) * box_size
                    y = (r + border) * box_size
                    rects.append(f'<rect x="{x}" y="{y}" width="{box_size}" height="{box_size}"/>')
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {dim} {dim}" '
            f'width="250" height="250" shape-rendering="crispEdges">'
            f'<rect width="100%" height="100%" fill="#ffffff"/>'
            f'<g fill="#111827">{"".join(rects)}</g></svg>'
        )


# ==============================================================================
# توليد أيقونة PNG نقيّة لتطبيق «جَو»
# ==============================================================================

def build_app_icon_png(size=180):
    rows = []
    cx, cy = size / 2.0, size / 2.0
    for y in range(size):
        row = bytearray([0])
        for x in range(size):
            r_bg = int(15 + (x / size) * 6)
            g_bg = int(118 + (y / size) * 26)
            b_bg = int(110 + (x / size) * 20)
            dx, dy = x - cx, y - cy
            dist = (dx * dx + dy * dy) ** 0.5
            is_white = False
            if dist <= size * 0.085:
                is_white = True
            elif dy < size * 0.12:
                for rad in (size * 0.20, size * 0.31):
                    if abs(dist - rad) <= size * 0.032 and abs(dx) <= rad * 0.85 and dy <= rad * 0.2:
                        is_white = True
            if is_white:
                row.extend((255, 255, 255, 255))
            else:
                row.extend((r_bg, g_bg, b_bg, 255))
        rows.append(bytes(row))
    raw_data = b"".join(rows)

    def png_chunk(chunk_type, data):
        chunk = chunk_type + data
        return struct.pack("!I", len(data)) + chunk + struct.pack("!I", zlib.crc32(chunk) & 0xffffffff)

    ihdr = struct.pack("!IIBBBBB", size, size, 8, 6, 0, 0, 0)
    idat = zlib.compress(raw_data, 9)
    return b"\x89PNG\r\n\x1a\n" + png_chunk(b"IHDR", ihdr) + png_chunk(b"IDAT", idat) + png_chunk(b"IEND", b"")


APP_ICON_PNG = build_app_icon_png(180)

MANIFEST_JSON = json.dumps({
    "name": "جَو — نقل لاسلكي فوري",
    "short_name": "جَو",
    "start_url": "/",
    "display": "standalone",
    "background_color": "#f4f6f9",
    "theme_color": "#0f766e",
    "icons": [{"src": "/icon.png", "sizes": "180x180", "type": "image/png"}]
}, ensure_ascii=False).encode('utf-8')


# ==============================================================================
# إعدادات الخادم، حفظ المجلد المختار، وتثبيت اختصار سطح المكتب
# ==============================================================================

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(BASE_DIR, "config.json")
DEFAULT_SAVE_ROOT = os.path.join(BASE_DIR, "ملفات_جو_المنقولة")

STATS_LOCK = threading.Lock()
TRANSFERRED_FILES = []


def load_save_root():
    if os.path.exists(CONFIG_PATH):
        try:
            with open(CONFIG_PATH, 'r', encoding='utf-8') as f:
                data = json.load(f)
                folder = data.get("save_root")
                if folder and os.path.isdir(folder):
                    return folder
        except Exception:
            pass
    os.makedirs(DEFAULT_SAVE_ROOT, exist_ok=True)
    return DEFAULT_SAVE_ROOT


def save_config_folder(folder_path):
    try:
        with open(CONFIG_PATH, 'w', encoding='utf-8') as f:
            json.dump({"save_root": folder_path}, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


SAVE_ROOT = load_save_root()


def pick_folder_dialog():
    try:
        import tkinter as tk
        from tkinter import filedialog
        root = tk.Tk()
        root.withdraw()
        root.attributes('-topmost', True)
        chosen = filedialog.askdirectory(
            title="اختر المجلد الذي تريد حفظ الملفات فيه",
            initialdir=SAVE_ROOT
        )
        root.destroy()
        if chosen:
            return os.path.normpath(chosen)
    except Exception:
        pass
    return None


def create_windows_desktop_shortcut():
    if platform.system() != "Windows":
        return False
    try:
        bat_path = os.path.join(BASE_DIR, "تشغيل_ويندوز.bat")
        ps_script = (
            "$ws = New-Object -ComObject WScript.Shell; "
            "$desktop = [Environment]::GetFolderPath('Desktop'); "
            "$sc = $ws.CreateShortcut((Join-Path $desktop 'جَو.lnk')); "
            f"$sc.TargetPath = '{bat_path}'; "
            f"$sc.WorkingDirectory = '{BASE_DIR}'; "
            "$sc.IconLocation = 'shell32.dll,127'; "
            "$sc.Save()"
        )
        subprocess.run(
            ["powershell", "-NoProfile", "-Command", ps_script],
            check=True,
            capture_output=True
        )
        return True
    except Exception:
        return False


def get_local_ip():
    ip = "127.0.0.1"
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(0.5)
        s.connect(("10.255.255.255", 1))
        ip = s.getsockname()[0]
        s.close()
    except Exception:
        try:
            ip = socket.gethostbyname(socket.gethostname())
        except Exception:
            pass
    return ip


def unique_filepath(folder, filename):
    safe_name = os.path.basename(filename).strip()
    if not safe_name:
        safe_name = f"ملف_{int(time.time())}.bin"
    for ch in ['/', '\\', ':', '*', '?', '"', '<', '>', '|']:
        safe_name = safe_name.replace(ch, '_')
    target = os.path.join(folder, safe_name)
    if not os.path.exists(target):
        return target, safe_name
    stem, ext = os.path.splitext(safe_name)
    counter = 1
    while True:
        cand_name = f"{stem}_{counter}{ext}"
        cand_path = os.path.join(folder, cand_name)
        if not os.path.exists(cand_path):
            return cand_path, cand_name
        counter += 1


def format_size(num_bytes):
    if num_bytes < 1024:
        return f"{num_bytes} بايت"
    elif num_bytes < 1024 * 1024:
        return f"{num_bytes / 1024:.1f} ك.ب"
    elif num_bytes < 1024 * 1024 * 1024:
        return f"{num_bytes / (1024 * 1024):.1f} م.ب"
    return f"{num_bytes / (1024 * 1024 * 1024):.2f} ج.ب"


def open_folder_in_os(path):
    system = platform.system()
    try:
        if system == "Windows":
            os.startfile(path)
        elif system == "Darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
        return True
    except Exception:
        return False


# ==============================================================================
# واجهات الويب (100% عربي RTL + تعليمات التثبيت + المشاركة بين كل الأجهزة)
# ==============================================================================

GUIDE_HTML_BLOCK = """
<div class="guide-box">
  <h3>طريقة تثبيت «جَو» على شاشة كل جهاز (شرح مصوّر)</h3>
  <div class="visual-guide-grid">

    <!-- محاكاة شاشة الآيفون والآيباد -->
    <div class="mock-card">
      <div class="mock-title">1. الآيفون والآيباد (متصفح Safari)</div>
      <div class="phone-frame">
        <div class="phone-top">جَو — 192.168.x.x</div>
        <div class="phone-body">
          <div class="popup-sheet">
            <div class="popup-row">نسخ الرابط</div>
            <div class="popup-row highlight">➕ إضافة إلى الصفحة الرئيسية <span class="badge-step">2</span></div>
          </div>
        </div>
        <div class="safari-bar">
          <span>◀</span><span>▶</span>
          <span class="share-btn-mock">⬆️ <span class="badge-step">1</span></span>
          <span>📖</span><span>📑</span>
        </div>
      </div>
      <div class="mock-caption">افتحي الرابط في <b>سفاري</b>، اضغطي زر المشاركة (1) بالأسفل ثم <b>إضافة إلى الصفحة الرئيسية</b> (2).</div>
    </div>

    <!-- محاكاة شاشة الأندرويد -->
    <div class="mock-card">
      <div class="mock-title">2. الأندرويد (متصفح Chrome)</div>
      <div class="phone-frame">
        <div class="chrome-bar">
          <span class="dots-mock">⋮ <span class="badge-step">1</span></span>
          <span class="addr-mock">192.168.x.x:8765</span>
        </div>
        <div class="phone-body">
          <div class="popup-sheet">
            <div class="popup-row">ترجمة الصفحة</div>
            <div class="popup-row highlight">📲 تثبيت التطبيق / للشاشة الرئيسية <span class="badge-step">2</span></div>
          </div>
        </div>
      </div>
      <div class="mock-caption">افتحي الرابط في <b>كروم</b>، اضغطي النقاط الثلاث (1) بالأعلى ثم <b>تثبيت التطبيق</b> (2).</div>
    </div>

    <!-- محاكاة اللابتوب + النقل بين جوالين -->
    <div class="mock-card">
      <div class="mock-title">3. اللابتوب والنقل بين الجوالات</div>
      <div class="desktop-frame">
        <div class="desktop-icon">
          <div class="jaw-tile">جَو</div>
          <span>جَو</span>
        </div>
        <div class="sync-diagram">
          <span>📱</span> ➔ <span>💻</span> ➔ <span>📱</span>
        </div>
      </div>
      <div class="mock-caption">على اللابتوب: افتحي أيقونة <b>«جَو»</b> من سطح المكتب.<br>بين جوالين: يرسل الأول من تبويب <b>«إرسال»</b> ويستلم الثاني من <b>«استلام»</b>.</div>
    </div>

  </div>
</div>
<style>
  .visual-guide-grid { display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px; }
  @media (max-width: 780px) { .visual-guide-grid { grid-template-columns: 1fr; } }
  .mock-card {
    background: #f8fafc; border: 1px solid #e2e8f0; border-radius: 14px; padding: 12px;
    display: flex; flex-direction: column; align-items: center; text-align: center;
  }
  .mock-title { font-weight: 700; font-size: 0.9rem; color: #0f766e; margin-bottom: 10px; }
  .phone-frame {
    width: 100%; max-width: 210px; height: 175px; background: #ffffff;
    border: 2px solid #cbd5e1; border-radius: 18px; overflow: hidden;
    display: flex; flex-direction: column; justify-content: space-between;
    box-shadow: 0 3px 10px rgba(0,0,0,0.05); margin-bottom: 10px;
  }
  .phone-top { background: #f1f5f9; font-size: 0.72rem; padding: 5px; color: #475569; direction: ltr; }
  .chrome-bar {
    background: #f1f5f9; padding: 5px 8px; display: flex; justify-content: space-between; align-items: center;
    font-size: 0.72rem; border-bottom: 1px solid #e2e8f0;
  }
  .addr-mock { background: #fff; padding: 2px 8px; border-radius: 10px; color: #475569; direction: ltr; }
  .dots-mock { font-weight: 900; font-size: 0.95rem; color: #dc2626; position: relative; }
  .phone-body { flex: 1; display: flex; align-items: center; justify-content: center; padding: 8px; background: #f8fafc; }
  .popup-sheet {
    width: 100%; background: #fff; border: 1px solid #cbd5e1; border-radius: 10px;
    padding: 6px; font-size: 0.72rem; text-align: right; box-shadow: 0 2px 6px rgba(0,0,0,0.06);
  }
  .popup-row { padding: 4px 6px; color: #64748b; border-radius: 6px; }
  .popup-row.highlight {
    background: #ccfbf1; color: #0f766e; font-weight: 700; border: 1.5px solid #0f766e; margin-top: 4px;
  }
  .safari-bar {
    background: #f1f5f9; border-top: 1px solid #e2e8f0; padding: 6px 10px;
    display: flex; justify-content: space-between; align-items: center; font-size: 0.85rem; color: #64748b;
  }
  .share-btn-mock {
    background: #fee2e2; border: 1.5px solid #dc2626; border-radius: 8px; padding: 1px 6px; color: #dc2626; font-weight: 700;
  }
  .badge-step {
    display: inline-block; background: #dc2626; color: #fff; border-radius: 50%;
    width: 16px; height: 16px; line-height: 16px; font-size: 0.68rem; text-align: center; margin-right: 3px;
  }
  .desktop-frame {
    width: 100%; max-width: 210px; height: 175px; background: linear-gradient(135deg, #ecfeff, #f0fdfa);
    border: 2px solid #cbd5e1; border-radius: 14px; padding: 14px;
    display: flex; flex-direction: column; justify-content: space-around; align-items: center;
    margin-bottom: 10px;
  }
  .desktop-icon { display: flex; flex-direction: column; align-items: center; gap: 4px; font-size: 0.8rem; font-weight: 700; }
  .jaw-tile {
    width: 52px; height: 52px; border-radius: 14px; background: #0f766e; color: #fff;
    display: flex; align-items: center; justify-content: center; font-size: 1.2rem; font-weight: 800;
    box-shadow: 0 4px 10px rgba(15,118,110,0.28);
  }
  .sync-diagram { font-size: 1.35rem; background: #fff; padding: 6px 14px; border-radius: 999px; border: 1px solid #cbd5e1; }
  .mock-caption { font-size: 0.8rem; color: #334155; line-height: 1.55; }
</style>
"""


def render_laptop_page(url, qr_svg):
    return f"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<link rel="icon" href="/icon.png" type="image/png">
<title>جَو — شاشة اللابتوب</title>
<style>
  :root {{
    --bg: #f4f6f9;
    --card: #ffffff;
    --primary: #0f766e;
    --primary-light: #ccfbf1;
    --text: #111827;
    --muted: #6b7280;
    --border: #e5e7eb;
    --success: #059669;
  }}
  * {{ box-sizing: border-box; font-family: 'Segoe UI', Tahoma, Arial, sans-serif; }}
  body {{ margin: 0; background: var(--bg); color: var(--text); min-height: 100vh; padding: 24px; }}
  .container {{ max-width: 1020px; margin: 0 auto; }}
  .header {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center;
    gap: 16px; margin-bottom: 20px;
  }}
  .brand h1 {{ margin: 0; font-size: 1.85rem; color: var(--primary); }}
  .brand p {{ margin: 4px 0 0; color: var(--muted); font-size: 0.95rem; }}
  .badge {{
    display: inline-flex; align-items: center; gap: 8px;
    background: var(--primary-light); color: var(--primary);
    padding: 8px 14px; border-radius: 999px; font-weight: 600; font-size: 0.9rem;
  }}
  .dot {{ width: 10px; height: 10px; background: var(--success); border-radius: 50%; display: inline-block; }}
  .grid {{ display: grid; grid-template-columns: 330px 1fr; gap: 20px; align-items: start; }}
  @media (max-width: 820px) {{ .grid {{ grid-template-columns: 1fr; }} }}
  .card {{
    background: var(--card); border: 1px solid var(--border);
    border-radius: 16px; padding: 20px; box-shadow: 0 2px 10px rgba(0,0,0,0.03);
  }}
  .qr-box {{
    display: flex; flex-direction: column; align-items: center; text-align: center;
  }}
  .qr-frame {{
    background: #fff; padding: 12px; border: 2px dashed var(--primary);
    border-radius: 16px; margin: 12px 0;
  }}
  .url-pill {{
    background: #f3f4f6; padding: 8px 12px; border-radius: 8px;
    font-family: monospace; font-size: 0.95rem; direction: ltr; color: #1f2937;
    word-break: break-all; margin-bottom: 12px; width: 100%;
  }}
  .steps {{ text-align: right; width: 100%; font-size: 0.9rem; color: #374151; line-height: 1.7; margin: 0; padding-right: 18px; }}
  .btn {{
    display: inline-flex; align-items: center; justify-content: center; gap: 8px;
    background: var(--primary); color: #fff; border: none; border-radius: 10px;
    padding: 9px 15px; font-size: 0.9rem; font-weight: 600; cursor: pointer;
    text-decoration: none;
  }}
  .btn:hover {{ opacity: 0.9; }}
  .btn-outline {{
    background: #fff; color: var(--primary); border: 1.5px solid var(--primary);
  }}
  .actions-row {{ display: flex; flex-wrap: wrap; gap: 8px; }}
  .stats-row {{
    display: grid; grid-template-columns: repeat(3, 1fr); gap: 12px; margin-bottom: 16px;
  }}
  .stat {{
    background: #f9fafb; border: 1px solid var(--border); border-radius: 12px;
    padding: 12px; text-align: center;
  }}
  .stat .num {{ font-size: 1.35rem; font-weight: 700; color: var(--primary); }}
  .stat .lbl {{ font-size: 0.82rem; color: var(--muted); margin-top: 2px; }}
  .list-header {{
    display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 10px; margin-bottom: 12px;
  }}
  .file-list {{ max-height: 310px; overflow-y: auto; display: flex; flex-direction: column; gap: 10px; }}
  .file-item {{
    display: flex; justify-content: space-between; align-items: center; gap: 12px;
    padding: 10px 14px; background: #f9fafb; border: 1px solid var(--border); border-radius: 10px;
  }}
  .file-info {{ display: flex; flex-direction: column; gap: 2px; overflow: hidden; }}
  .file-name {{ font-weight: 600; font-size: 0.95rem; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }}
  .file-meta {{ font-size: 0.8rem; color: var(--muted); }}
  .empty {{ text-align: center; color: var(--muted); padding: 40px 16px; font-size: 0.95rem; }}
  .path-note {{
    margin-top: 14px; padding: 11px 14px; background: #f0fdfa; border: 1px solid #99f6e4;
    border-radius: 10px; font-size: 0.86rem; color: #115e59; word-break: break-all;
  }}
  .guide-box {{
    margin-top: 20px; background: #fff; border: 1px solid var(--border);
    border-radius: 16px; padding: 18px 20px;
  }}
  .guide-box h3 {{ margin: 0 0 12px; font-size: 1.05rem; color: var(--primary); }}
  .guide-grid {{ display: grid; grid-template-columns: repeat(2, 1fr); gap: 12px; }}
  @media (max-width: 720px) {{ .guide-grid {{ grid-template-columns: 1fr; }} }}
  .guide-item {{
    background: #f9fafb; border: 1px solid var(--border); border-radius: 12px; padding: 12px 14px;
    font-size: 0.88rem; line-height: 1.6;
  }}
  .guide-item strong {{ color: #111827; display: block; margin-bottom: 4px; }}
  .guide-item p {{ margin: 0; color: #374151; }}
</style>
</head>
<body>
<div class="container">
  <div class="header">
    <div class="brand">
      <h1>جَو — نقل لاسلكي فوري</h1>
      <p>نقل الصور والفيديوهات والملفات بين الآيفون والآيباد والأندرويد واللابتوب بجودتها الأصلية</p>
    </div>
    <div class="badge"><span class="dot"></span> يعمل محلياً بدون إنترنت</div>
  </div>

  <div class="grid">
    <div class="card qr-box">
      <h2 style="margin:0; font-size:1.1rem;">امسح الباركود بكاميرا الجوال أو الآيباد</h2>
      <div class="qr-frame">{qr_svg}</div>
      <div class="url-pill">{url}</div>
      <ol class="steps">
        <li>اشبك الأجهزة على <strong>نفس شبكة الواي فاي</strong>.</li>
        <li>امسح الباركود لتبادل الملفات بين الجوال واللابتوب أو بين جوالين.</li>
      </ol>
    </div>

    <div class="card">
      <div class="stats-row">
        <div class="stat">
          <div class="num" id="totalCount">0</div>
          <div class="lbl">ملف مشارك</div>
        </div>
        <div class="stat">
          <div class="num" id="totalSize">0 م.ب</div>
          <div class="lbl">الحجم الكلي</div>
        </div>
        <div class="stat">
          <div class="num" id="lastTime">—</div>
          <div class="lbl">آخر وصول</div>
        </div>
      </div>

      <div class="list-header">
        <h2 style="margin:0; font-size:1.08rem;">الملفات المتاحة والمحفوظة</h2>
        <div class="actions-row">
          <label class="btn btn-outline" for="laptopUploadInput" style="cursor:pointer;">إرسال ملف للجوالات</label>
          <input id="laptopUploadInput" type="file" multiple style="display:none;">
          <button class="btn btn-outline" onclick="chooseFolder()">تغيير مجلد الحفظ</button>
          <button class="btn" onclick="openFolder()">فتح مجلد الحفظ</button>
        </div>
      </div>

      <div class="file-list" id="fileList">
        <div class="empty">بانتظار إرسال الصور أو الفيديوهات أو الملفات...</div>
      </div>

      <div class="path-note">
        <strong>مكان الحفظ الحالي:</strong> <span dir="ltr" id="saveRootPath">{SAVE_ROOT}</span>
      </div>
    </div>
  </div>

  {GUIDE_HTML_BLOCK}
</div>

<script>
document.getElementById('laptopUploadInput').addEventListener('change', async (e) => {{
  const files = Array.from(e.target.files || []);
  for (const f of files) {{
    await fetch('/upload', {{
      method: 'POST',
      headers: {{ 'X-File-Name': encodeURIComponent(f.name) }},
      body: f
    }});
  }}
  e.target.value = '';
  refreshStatus();
}});

async function refreshStatus() {{
  try {{
    const res = await fetch('/api/status');
    const data = await res.json();
    document.getElementById('totalCount').textContent = data.count;
    document.getElementById('totalSize').textContent = data.total_size_fmt;
    document.getElementById('lastTime').textContent = data.last_time || '—';
    if (data.save_root) {{
      document.getElementById('saveRootPath').textContent = data.save_root;
    }}

    const listEl = document.getElementById('fileList');
    if (data.files.length === 0) {{
      listEl.innerHTML = '<div class="empty">بانتظار إرسال الصور أو الفيديوهات أو الملفات...</div>';
      return;
    }}
    listEl.innerHTML = data.files.map(f => `
      <div class="file-item">
        <div class="file-info">
          <div class="file-name">${{f.name}}</div>
          <div class="file-meta">${{f.size_fmt}} • ${{f.time}} • المجلد: ${{f.folder}}</div>
        </div>
        <span style="color:#059669; font-weight:700; font-size:0.86rem;">متاح ✓</span>
      </div>
    `).join('');
  }} catch (e) {{}}
}}

async function openFolder() {{
  await fetch('/api/open-folder', {{ method: 'POST' }});
}}

async function chooseFolder() {{
  const res = await fetch('/api/choose-folder', {{ method: 'POST' }});
  const data = await res.json();
  if (data.ok && data.save_root) {{
    document.getElementById('saveRootPath').textContent = data.save_root;
  }}
}}

refreshStatus();
setInterval(refreshStatus, 1800);
</script>
</body>
</html>"""


MOBILE_PAGE_HTML = f"""<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="default">
<meta name="apple-mobile-web-app-title" content="جَو">
<meta name="theme-color" content="#0f766e">
<link rel="manifest" href="/manifest.json">
<link rel="apple-touch-icon" href="/icon.png">
<link rel="icon" href="/icon.png" type="image/png">
<title>جَو — نقل ومشاركة</title>
<style>
  :root {{
    --bg: #f4f6f9;
    --card: #ffffff;
    --primary: #0f766e;
    --text: #111827;
    --muted: #6b7280;
    --border: #e5e7eb;
  }}
  * {{ box-sizing: border-box; font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Tahoma, Arial, sans-serif; }}
  body {{ margin: 0; background: var(--bg); color: var(--text); padding: 14px; min-height: 100vh; }}
  .wrap {{ max-width: 560px; margin: 0 auto; }}
  .card {{
    background: var(--card); border-radius: 18px; padding: 18px;
    border: 1px solid var(--border); box-shadow: 0 4px 14px rgba(0,0,0,0.04);
  }}
  h1 {{ margin: 0 0 4px; font-size: 1.55rem; color: var(--primary); text-align: center; }}
  .sub {{ margin: 0 0 14px; text-align: center; color: var(--muted); font-size: 0.88rem; }}
  .tabs {{
    display: grid; grid-template-columns: 1fr 1fr; gap: 8px;
    background: #f1f5f9; padding: 5px; border-radius: 12px; margin-bottom: 16px;
  }}
  .tab-btn {{
    padding: 10px; border: none; border-radius: 9px; background: transparent;
    font-size: 0.94rem; font-weight: 700; color: var(--muted); cursor: pointer;
  }}
  .tab-btn.active {{ background: #fff; color: var(--primary); box-shadow: 0 1px 4px rgba(0,0,0,0.08); }}
  .pick-grid {{ display: grid; grid-template-columns: 1fr; gap: 10px; }}
  .pick-btn {{
    display: flex; flex-direction: column; align-items: center; justify-content: center;
    gap: 4px; width: 100%; padding: 20px 14px; border-radius: 14px;
    border: 2px dashed var(--primary); background: #f0fdfa; color: var(--primary);
    font-size: 1rem; font-weight: 700; cursor: pointer; text-align: center;
  }}
  .pick-btn.secondary {{
    border-style: solid; border-width: 1.5px; background: #ffffff; padding: 14px;
    font-size: 0.94rem;
  }}
  .pick-btn small {{ font-weight: 400; font-size: 0.82rem; color: #0f766e; }}
  input[type="file"] {{ display: none; }}
  .summary {{
    margin: 14px 0; padding: 10px 14px; background: #f9fafb;
    border-radius: 10px; border: 1px solid var(--border);
    display: none; justify-content: space-between; font-size: 0.9rem; font-weight: 600;
  }}
  .send-btn {{
    width: 100%; padding: 14px; border: none; border-radius: 12px;
    background: var(--primary); color: #fff; font-size: 1.05rem; font-weight: 700;
    cursor: pointer; margin-top: 6px; display: none;
  }}
  .send-btn:disabled {{ opacity: 0.55; cursor: not-allowed; }}
  .list {{ margin-top: 14px; display: flex; flex-direction: column; gap: 10px; }}
  .item {{
    background: #f9fafb; border: 1px solid var(--border); border-radius: 12px; padding: 11px 12px;
  }}
  .item-top {{ display: flex; justify-content: space-between; align-items: center; gap: 8px; margin-bottom: 6px; }}
  .item-name {{ font-size: 0.9rem; font-weight: 600; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; max-width: 68%; }}
  .item-status {{ font-size: 0.82rem; font-weight: 600; color: var(--muted); }}
  .bar-bg {{ width: 100%; height: 8px; background: #e5e7eb; border-radius: 999px; overflow: hidden; }}
  .bar-fill {{ height: 100%; width: 0%; background: var(--primary); transition: width 0.1s linear; }}
  .done-banner {{
    display: none; margin-top: 14px; padding: 12px; border-radius: 12px;
    background: #ecfdf5; border: 1px solid #a7f3d0; color: #065f46;
    text-align: center; font-weight: 700; font-size: 0.94rem;
  }}
  .dl-item {{
    display: flex; justify-content: space-between; align-items: center; gap: 10px;
    background: #f9fafb; border: 1px solid var(--border); border-radius: 12px; padding: 11px 12px;
  }}
  .dl-btn {{
    background: var(--primary); color: #fff; text-decoration: none;
    padding: 8px 14px; border-radius: 9px; font-size: 0.86rem; font-weight: 700; white-space: nowrap;
  }}
  .empty {{ text-align: center; color: var(--muted); padding: 28px 12px; font-size: 0.9rem; }}
  .guide-box {{
    margin-top: 16px; padding-top: 14px; border-top: 1px solid var(--border);
  }}
  .guide-box h3 {{ margin: 0 0 10px; font-size: 0.98rem; color: var(--primary); }}
  .guide-grid {{ display: grid; grid-template-columns: 1fr; gap: 8px; }}
  .guide-item {{
    background: #f8fafc; border: 1px solid var(--border); border-radius: 10px;
    padding: 10px 12px; font-size: 0.83rem; line-height: 1.55;
  }}
  .guide-item strong {{ color: #111827; display: block; margin-bottom: 2px; }}
  .guide-item p {{ margin: 0; color: #374151; }}
</style>
</head>
<body>
<div class="wrap">
  <div class="card">
    <h1>جَو</h1>
    <p class="sub">نقل ومشاركة الصور والفيديوهات والملفات بجودتها الأصلية</p>
    <div style="text-align:center; margin-bottom:14px;">
      <button type="button" onclick="toggleMobileQR()" style="background:#f0fdfa; color:#0f766e; border:1.5px solid #0f766e; border-radius:999px; padding:7px 16px; font-size:0.86rem; font-weight:700; cursor:pointer;">
        عرض الباركود لجهاز آخر (مسح مباشر)
      </button>
      <div id="mobileQrBox" style="display:none; margin-top:12px; padding:14px; background:#fff; border:2px dashed #0f766e; border-radius:14px;">
        <img src="/qr.svg" alt="QR" style="width:210px; height:210px; display:block; margin:0 auto;">
        <div style="font-size:0.8rem; color:#475569; margin-top:8px;">وجّه كاميرا الجوال أو الآيباد الآخر نحو هذا الباركود</div>
      </div>
    </div>

    <div class="tabs">
      <button class="tab-btn active" id="tabSendBtn" onclick="switchTab('send')">إرسال ملفات</button>
      <button class="tab-btn" id="tabRecvBtn" onclick="switchTab('recv')">استلام من الأجهزة (<span id="recvBadge">0</span>)</button>
    </div>

    <div id="sendView">
      <div class="pick-grid">
        <label class="pick-btn" for="mediaInput">
          <span>اختيار صور وفيديوهات من الألبوم</span>
          <small>تحديد متعدد بدون تقليل الجودة</small>
        </label>
        <label class="pick-btn secondary" for="anyFileInput">
          <span>اختيار ملفات أخرى (PDF، مستندات، صوت...)</span>
        </label>
      </div>

      <input id="mediaInput" type="file" multiple accept="image/*,video/*">
      <input id="anyFileInput" type="file" multiple>

      <div class="summary" id="summary">
        <span id="selCount">0 ملف</span>
        <span id="selSize">0 م.ب</span>
      </div>

      <button class="send-btn" id="sendBtn" onclick="startUpload()">إرسال الآن</button>
      <div class="done-banner" id="doneBanner">تم النقل بنجاح! أصبح متاحاً على اللابتوب وعلى أي جهاز آخر.</div>
      <div class="list" id="fileList"></div>
    </div>

    <div id="recvView" style="display:none;">
      <p style="margin:0 0 10px; font-size:0.86rem; color:var(--muted);">
        أي صورة أو فيديو أو ملف يُرسل من جهاز آخر سيظهر هنا لتنزيله فوراً على هذا الجهاز:
      </p>
      <div class="list" id="recvList">
        <div class="empty">لا توجد ملفات مشاركة حالياً</div>
      </div>
    </div>

    {GUIDE_HTML_BLOCK}
  </div>
</div>

<script>
let selectedFiles = [];
const mediaInput = document.getElementById('mediaInput');
const anyFileInput = document.getElementById('anyFileInput');
const summary = document.getElementById('summary');
const sendBtn = document.getElementById('sendBtn');
const fileList = document.getElementById('fileList');
const doneBanner = document.getElementById('doneBanner');

function toggleMobileQR() {{
  const box = document.getElementById('mobileQrBox');
  box.style.display = (box.style.display === 'none') ? 'block' : 'none';
}}

function switchTab(tab) {{
  const isSend = tab === 'send';
  document.getElementById('sendView').style.display = isSend ? 'block' : 'none';
  document.getElementById('recvView').style.display = isSend ? 'none' : 'block';
  document.getElementById('tabSendBtn').classList.toggle('active', isSend);
  document.getElementById('tabRecvBtn').classList.toggle('active', !isSend);
  if (!isSend) loadSharedFiles();
}}

function fmtSize(bytes) {{
  if (bytes < 1024 * 1024) return (bytes / 1024).toFixed(1) + ' ك.ب';
  if (bytes < 1024 * 1024 * 1024) return (bytes / (1024 * 1024)).toFixed(1) + ' م.ب';
  return (bytes / (1024 * 1024 * 1024)).toFixed(2) + ' ج.ب';
}}

function handlePicked(filesObj) {{
  selectedFiles = Array.from(filesObj || []);
  doneBanner.style.display = 'none';
  if (selectedFiles.length === 0) {{
    summary.style.display = 'none';
    sendBtn.style.display = 'none';
    fileList.innerHTML = '';
    return;
  }}
  const totalBytes = selectedFiles.reduce((acc, f) => acc + f.size, 0);
  document.getElementById('selCount').textContent = selectedFiles.length + ' ملف محدد';
  document.getElementById('selSize').textContent = fmtSize(totalBytes);
  summary.style.display = 'flex';
  sendBtn.style.display = 'block';
  sendBtn.disabled = false;
  sendBtn.textContent = 'إرسال الآن';

  fileList.innerHTML = selectedFiles.map((f, i) => `
    <div class="item" id="item-${{i}}">
      <div class="item-top">
        <span class="item-name">${{f.name}}</span>
        <span class="item-status" id="st-${{i}}">${{fmtSize(f.size)}}</span>
      </div>
      <div class="bar-bg"><div class="bar-fill" id="bar-${{i}}"></div></div>
    </div>
  `).join('');
}}

mediaInput.addEventListener('change', () => handlePicked(mediaInput.files));
anyFileInput.addEventListener('change', () => handlePicked(anyFileInput.files));

function uploadOne(file, index) {{
  return new Promise((resolve, reject) => {{
    const xhr = new XMLHttpRequest();
    xhr.open('POST', '/upload', true);
    xhr.setRequestHeader('X-File-Name', encodeURIComponent(file.name));
    xhr.upload.onprogress = (e) => {{
      if (e.lengthComputable) {{
        const pct = Math.round((e.loaded / e.total) * 100);
        document.getElementById('bar-' + index).style.width = pct + '%';
        document.getElementById('st-' + index).textContent = pct + '%';
      }}
    }};
    xhr.onload = () => {{
      if (xhr.status >= 200 && xhr.status < 300) {{
        document.getElementById('bar-' + index).style.width = '100%';
        document.getElementById('bar-' + index).style.background = '#059669';
        document.getElementById('st-' + index).textContent = 'تم النقل ✓';
        document.getElementById('st-' + index).style.color = '#059669';
        resolve();
      }} else {{
        document.getElementById('st-' + index).textContent = 'فشل النقل';
        document.getElementById('st-' + index).style.color = '#dc2626';
        reject();
      }}
    }};
    xhr.onerror = () => {{
      document.getElementById('st-' + index).textContent = 'انقطع الاتصال';
      document.getElementById('st-' + index).style.color = '#dc2626';
      reject();
    }};
    xhr.send(file);
  }});
}}

async function startUpload() {{
  if (selectedFiles.length === 0) return;
  sendBtn.disabled = true;
  sendBtn.textContent = 'جاري النقل... لا تغلق الصفحة';
  let allOk = true;
  for (let i = 0; i < selectedFiles.length; i++) {{
    try {{
      await uploadOne(selectedFiles[i], i);
    }} catch (e) {{
      allOk = false;
    }}
  }}
  sendBtn.disabled = false;
  sendBtn.textContent = 'اختيار وإرسال ملفات أخرى';
  if (allOk) {{
    doneBanner.style.display = 'block';
    loadSharedFiles();
  }}
}}

async function loadSharedFiles() {{
  try {{
    const res = await fetch('/api/status');
    const data = await res.json();
    document.getElementById('recvBadge').textContent = data.count;
    const recvList = document.getElementById('recvList');
    if (data.files.length === 0) {{
      recvList.innerHTML = '<div class="empty">لا توجد ملفات مشاركة حالياً</div>';
      return;
    }}
    recvList.innerHTML = data.files.map(f => `
      <div class="dl-item">
        <div style="overflow:hidden;">
          <div class="item-name" style="max-width:100%;">${{f.name}}</div>
          <div style="font-size:0.78rem; color:#6b7280;">${{f.size_fmt}} • ${{f.time}}</div>
        </div>
        <a class="dl-btn" href="/download/${{encodeURIComponent(f.folder)}}/${{encodeURIComponent(f.name)}}" download="${{f.name}}">تنزيل</a>
      </div>
    `).join('');
  }} catch (e) {{}}
}}

loadSharedFiles();
setInterval(loadSharedFiles, 2500);
</script>
</body>
</html>
"""


class NaqelHandler(http.server.BaseHTTPRequestHandler):
    server_version = "JawLocal/2.1"

    def log_message(self, format, *args):
        pass

    def _send_bytes(self, data, content_type, status=200):
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(data)

    def _send_html(self, html_str, status=200):
        self._send_bytes(html_str.encode('utf-8'), 'text/html; charset=utf-8', status)

    def _send_json(self, obj, status=200):
        self._send_bytes(json.dumps(obj, ensure_ascii=False).encode('utf-8'), 'application/json; charset=utf-8', status)

    def do_GET(self):
        path = urllib.parse.urlparse(self.path).path
        if path == '/laptop':
            self._send_html(render_laptop_page(self.server.mobile_url, self.server.qr_svg))
        elif path == '/qr.svg':
            self._send_bytes(self.server.qr_svg.encode('utf-8'), 'image/svg+xml; charset=utf-8')
        elif path == '/icon.png':
            self._send_bytes(APP_ICON_PNG, 'image/png')
        elif path == '/manifest.json':
            self._send_bytes(MANIFEST_JSON, 'application/manifest+json; charset=utf-8')
        elif path == '/api/status':
            with STATS_LOCK:
                total_bytes = sum(f['size'] for f in TRANSFERRED_FILES)
                last_time = TRANSFERRED_FILES[0]['time'] if TRANSFERRED_FILES else None
                payload = {
                    'count': len(TRANSFERRED_FILES),
                    'total_size_fmt': format_size(total_bytes),
                    'last_time': last_time,
                    'save_root': SAVE_ROOT,
                    'files': TRANSFERRED_FILES[:50],
                }
            self._send_json(payload)
        elif path.startswith('/download/'):
            parts = path[len('/download/'):].split('/', 1)
            if len(parts) != 2:
                self._send_json({'error': 'Bad request'}, 400)
                return
            folder_part = os.path.basename(urllib.parse.unquote(parts[0]))
            file_part = os.path.basename(urllib.parse.unquote(parts[1]))
            root_real = os.path.realpath(SAVE_ROOT)
            target_real = os.path.realpath(os.path.join(SAVE_ROOT, folder_part, file_part))
            if not target_real.startswith(root_real + os.sep) or not os.path.isfile(target_real):
                self._send_json({'error': 'Not found'}, 404)
                return
            ctype, _ = mimetypes.guess_type(target_real)
            if not ctype:
                ctype = 'application/octet-stream'
            fsize = os.path.getsize(target_real)
            self.send_response(200)
            self.send_header('Content-Type', ctype)
            self.send_header('Content-Length', str(fsize))
            encoded_name = urllib.parse.quote(file_part)
            self.send_header('Content-Disposition', f"attachment; filename*=UTF-8''{encoded_name}")
            self.end_headers()
            with open(target_real, 'rb') as fp:
                while True:
                    chunk = fp.read(65536)
                    if not chunk:
                        break
                    self.wfile.write(chunk)
        else:
            self._send_html(MOBILE_PAGE_HTML)

    def do_POST(self):
        global SAVE_ROOT
        path = urllib.parse.urlparse(self.path).path
        if path == '/api/open-folder':
            ok = open_folder_in_os(SAVE_ROOT)
            self._send_json({'ok': ok})
            return

        if path == '/api/choose-folder':
            chosen = pick_folder_dialog()
            if chosen and os.path.isdir(chosen):
                SAVE_ROOT = chosen
                save_config_folder(chosen)
                self._send_json({'ok': True, 'save_root': SAVE_ROOT})
            else:
                self._send_json({'ok': False, 'save_root': SAVE_ROOT})
            return

        if path == '/upload':
            raw_name = self.headers.get('X-File-Name', 'file.bin')
            filename = urllib.parse.unquote(raw_name)
            try:
                content_length = int(self.headers.get('Content-Length', '0'))
            except ValueError:
                self._send_json({'error': 'Invalid Content-Length'}, 400)
                return

            date_folder_name = datetime.now().strftime('%Y-%m-%d')
            day_dir = os.path.join(SAVE_ROOT, date_folder_name)
            os.makedirs(day_dir, exist_ok=True)
            target_path, final_name = unique_filepath(day_dir, filename)

            remaining = content_length
            chunk_size = 65536
            received = 0
            try:
                with open(target_path, 'wb') as out:
                    while remaining > 0:
                        chunk = self.rfile.read(min(chunk_size, remaining))
                        if not chunk:
                            break
                        out.write(chunk)
                        received += len(chunk)
                        remaining -= len(chunk)
            except Exception as exc:
                if os.path.exists(target_path):
                    try:
                        os.remove(target_path)
                    except OSError:
                        pass
                self._send_json({'error': str(exc)}, 500)
                return

            now_str = datetime.now().strftime('%H:%M:%S')
            with STATS_LOCK:
                TRANSFERRED_FILES.insert(0, {
                    'name': final_name,
                    'size': received,
                    'size_fmt': format_size(received),
                    'time': now_str,
                    'folder': date_folder_name,
                })
            print(f"[{now_str}] تم استلام: {final_name} ({format_size(received)})")
            self._send_json({'ok': True, 'name': final_name, 'size': received})
            return

        self._send_json({'error': 'Not found'}, 404)


class ThreadedHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def find_free_port(preferred=8765):
    for port in range(preferred, preferred + 20):
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            try:
                s.bind(('0.0.0.0', port))
                return port
            except OSError:
                continue
    return 0


def main():
    create_windows_desktop_shortcut()

    local_ip = get_local_ip()
    port = find_free_port(8765)
    server = ThreadedHTTPServer(('0.0.0.0', port), NaqelHandler)
    actual_port = server.server_address[1]

    mobile_url = f"http://{local_ip}:{actual_port}"
    laptop_url = f"http://127.0.0.1:{actual_port}/laptop"
    server.mobile_url = mobile_url
    server.qr_svg = PureQR.to_svg(mobile_url)

    print("=" * 60)
    print("  برنامج «جَو» للنقل اللاسلكي يعمل الآن!")
    print(f"  افتح على اللابتوب: {laptop_url}")
    print(f"  رابط الجوال:        {mobile_url}")
    print(f"  مجلد الحفظ:         {SAVE_ROOT}")
    print("  لإيقاف البرنامج اضغط Ctrl+C أو أغلق هذه النافذة.")
    print("=" * 60)

    threading.Timer(0.6, lambda: webbrowser.open(laptop_url)).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nتم إيقاف «جَو».")
        server.server_close()


if __name__ == '__main__':
    main()
