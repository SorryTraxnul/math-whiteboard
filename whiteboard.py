#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MathBoard — доска для математики, геометрии и теории графов (Windows, tkinter)
==============================================================================
Запуск: python whiteboard.py (или готовый MathBoard.exe, без установки Python).

* тёмный фон: пустой / клетка / координатная сетка с осями X и Y;
* плавный маркер, 5 цветов (1–5), 3 толщины, объектный ластик (E);
* отрезок, прямая, стрелка, окружность (от центра по радиусу), треугольник,
  прямоугольник (Shift — привязка к 0°/45°/90° и квадрат);
* вставка картинок и скриншотов из буфера обмена (Ctrl+V / кнопка) с
  перетаскиванием, масштабированием за уголок и нижним слоем после фиксации;
* автоматические точки пересечения фигур (жёлтые) и магнитная привязка к ним
  и к вершинам/концам фигур при рисовании;
* построитель графиков функций: несколько формул, свой цвет у каждой,
  зум колесом, перетаскивание, отметки пересечений графиков и осей,
  интерактивный параметр a (ползунок, точный ввод, анимация) и неявные
  уравнения F(x, y) = 0 через Marching Squares;
* вершины графа с автонумерацией (1,2,3… или A,B,C…) и рёбра (линия/стрелка);
* Ctrl+Z / Ctrl+Y — отмена и возврат, кнопка «Очистить»;
* автосохранение в board_autosave.json при закрытии и каждые 20 секунд.
"""

import base64
import ctypes
import io
import json
import math
import os
import re
import sys
import time
import tkinter as tk

try:
    from PIL import Image, ImageGrab, ImageTk
    PIL_OK = True
except Exception:          # Pillow не обязателен для рисования — только для вставки картинок
    PIL_OK = False

# при сборке PyInstaller (--onefile) __file__ лежит во временной папке,
# поэтому автосохранение кладём рядом с .exe, а не внутрь распаковки
if getattr(sys, "frozen", False):
    APP_DIR = os.path.dirname(os.path.abspath(sys.executable))
else:
    APP_DIR = os.path.dirname(os.path.abspath(__file__))
SAVE_FILE = os.path.join(APP_DIR, "board_autosave.json")
ERROR_FILE = os.path.join(APP_DIR, "board_error.log")
BOARD_TITLE = "Доска — математика и графы"

# ------------------------------------------------------------------ тема ---
BG_APP = "#121418"
PANEL = "#1b1e24"
HDR = "#7d8696"
BTN = "#242832"
BTN_HOVER = "#2e3340"
FG = "#e8eaf0"
MUTED = "#9aa0a6"
ACCENT = "#4f8cff"
CANVAS_BG = {"dark": "#16181c", "cells": "#15171b", "coords": "#101216"}
PLOT_BG = "#0f1216"
GRID_LINE = "#242833"
GRID_SOFT = "#1d2129"
AXIS = "#5c6474"
IX_COLOR = "#ffe066"        # цвет точек пересечения
SNAP_COLOR = "#4de1ff"      # цвет магнитной привязки

COLORS = [("#ffffff", "1"), ("#ff5c5c", "2"), ("#5c9bff", "3"),
          ("#4fd17a", "4"), ("#ffd75c", "5")]
FUNC_PALETTE = ["#5c9bff", "#ffd75c", "#ff6b6b", "#4fd17a",
                "#c08cff", "#4dd6e8", "#ff9f43", "#f368e0"]
THICKNESS = [(2, "Тонко"), (4, "Средне"), (7, "Толсто")]
VERTEX_R = 18
GRID_NAMES = {"dark": "Тёмный", "cells": "Клетка", "coords": "Координаты"}
TOOLS = [
    ("marker", "Маркер (B)"),
    ("eraser", "Ластик (E)"),
    ("segment", "Отрезок"),
    ("line", "Прямая"),
    ("arrow", "Стрелка"),
    ("ellipse", "Окружность"),
    ("triangle", "Треугольник"),
    ("rect", "Прямоугольник"),
    ("vertex", "Вершина графа"),
    ("edge", "Ребро"),
]
SHAPE_TOOLS = ("segment", "line", "arrow", "ellipse", "triangle", "rect")
SNAP_DIST = 13.0
ZOOM_MIN = 0.15
ZOOM_MAX = 12.0


# ===================================================== 2D-геометрия ========
def dist(a, b):
    return math.hypot(a[0] - b[0], a[1] - b[1])


def dist_point_segment(p, a, b):
    ax, ay = a
    bx, by = b
    dx, dy = bx - ax, by - ay
    if dx == 0 and dy == 0:
        return dist(p, a)
    t = ((p[0] - ax) * dx + (p[1] - ay) * dy) / float(dx * dx + dy * dy)
    t = max(0.0, min(1.0, t))
    return dist(p, (ax + dx * t, ay + dy * t))


def dist_point_polyline(p, points):
    if not points:
        return 1e9
    if len(points) == 1:
        return dist(p, points[0])
    return min(dist_point_segment(p, points[i], points[i + 1])
               for i in range(len(points) - 1))


def snap45(p1, p2):
    """Привязка направления к кратным 45°."""
    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
    length = math.hypot(dx, dy)
    if length < 1e-6:
        return p2
    step = math.pi / 4
    ang = round(math.atan2(dy, dx) / step) * step
    return (p1[0] + math.cos(ang) * length, p1[1] + math.sin(ang) * length)


def square_bbox(p1, p2):
    """Превращает прямоугольник в квадрат (для Shift)."""
    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
    side = max(abs(dx), abs(dy))
    return (p1[0] + (side if dx >= 0 else -side),
            p1[1] + (side if dy >= 0 else -side))


def clip_infinite(p1, p2, w, h):
    """Точки пересечения бесконечной прямой с холстом (для инструмента «Прямая»)."""
    x1, y1 = p1
    dx, dy = p2[0] - x1, p2[1] - y1
    if abs(dx) < 1e-9 and abs(dy) < 1e-9:
        return None
    t0, t1 = -1e9, 1e9
    for pos, delta, lo, hi in ((x1, dx, 0, w), (y1, dy, 0, h)):
        if abs(delta) < 1e-9:
            if pos < lo or pos > hi:
                return None
        else:
            a, b = (lo - pos) / delta, (hi - pos) / delta
            if a > b:
                a, b = b, a
            t0, t1 = max(t0, a), min(t1, b)
    if t0 > t1:
        return None
    return ((x1 + dx * t0, y1 + dy * t0), (x1 + dx * t1, y1 + dy * t1))


def smooth_points(points, iterations=1):
    """Сглаживание штриха (Chaikin) — чтобы линии были плавными, а не рваными."""
    pts = points
    for _ in range(iterations):
        if len(pts) < 3:
            return pts
        out = [list(pts[0])]
        for i in range(len(pts) - 1):
            p, q = pts[i], pts[i + 1]
            out.append([p[0] * 0.75 + q[0] * 0.25, p[1] * 0.75 + q[1] * 0.25])
            out.append([p[0] * 0.25 + q[0] * 0.75, p[1] * 0.25 + q[1] * 0.75])
        out.append(list(pts[-1]))
        pts = out
    return pts


def alpha_label(index):
    """0 -> A, 25 -> Z, 26 -> AA ..."""
    s = ""
    i = index + 1
    while i > 0:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


# ------------------------------------------- пересечения фигур (2D) -------
def ellipse_params(obj):
    """Параметры эллипса (cx, cy, rx, ry) в мировых координатах.

    Новый формат: {"cx", "cy", "r"} — окружность с центром в точке нажатия.
    Старый формат (для совместимости с прежними сохранениями): {"p1", "p2"} —
    ограничивающий прямоугольник.
    """
    if "cx" in obj:
        r = float(obj.get("r", 0.0))
        return float(obj["cx"]), float(obj["cy"]), r, r
    x1, y1 = obj["p1"]
    x2, y2 = obj["p2"]
    return ((x1 + x2) / 2.0, (y1 + y2) / 2.0,
            abs(x2 - x1) / 2.0, abs(y2 - y1) / 2.0)


def geo_primitives(objects):
    """Математические примитивы всех нарисованных фигур (в координатах холста).

    Отрезки/стрелки -> конечные отрезки, прямая -> бесконечная прямая,
    эллипс/окружность -> эллипс (rx, ry), стороны прямоугольника и
    треугольника -> отрезки.
    """
    prims = []
    for o in objects:
        k = o["kind"]
        oid = o.get("id")
        if k in ("segment", "arrow"):
            prims.append({"t": "seg", "a": tuple(o["p1"]), "b": tuple(o["p2"]), "id": oid})
        elif k == "line":
            prims.append({"t": "line", "a": tuple(o["p1"]), "b": tuple(o["p2"]), "id": oid})
        elif k == "ellipse":
            cx, cy, rx, ry = ellipse_params(o)
            if rx >= 1.5 and ry >= 1.5:
                prims.append({"t": "ell", "c": (cx, cy), "rx": rx, "ry": ry,
                              "circle": abs(rx - ry) <= 0.75, "id": oid})
        elif k == "rect":
            x1, y1 = o["p1"]
            x2, y2 = o["p2"]
            cs = [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]
            for i in range(4):
                prims.append({"t": "seg", "a": cs[i], "b": cs[(i + 1) % 4], "id": oid})
        elif k == "triangle":
            x1, y1 = o["p1"]
            x2, y2 = o["p2"]
            cs = [((x1 + x2) / 2.0, y1), (x1, y2), (x2, y2)]
            for i in range(3):
                prims.append({"t": "seg", "a": cs[i], "b": cs[(i + 1) % 3], "id": oid})
    return prims


def _ix_line_line(p, q):
    (x1, y1), (x2, y2) = p["a"], p["b"]
    (x3, y3), (x4, y4) = q["a"], q["b"]
    den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
    if abs(den) < 1e-9:
        return []
    t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
    u = -((x1 - x2) * (y1 - y3) - (y1 - y2) * (x1 - x3)) / den
    if p["t"] == "seg" and not (-1e-6 <= t <= 1.0 + 1e-6):
        return []
    if q["t"] == "seg" and not (-1e-6 <= u <= 1.0 + 1e-6):
        return []
    return [(x1 + t * (x2 - x1), y1 + t * (y2 - y1))]


def _ix_line_ell(p, e):
    """Пересечение отрезка/прямой с эллипсом (аналитически, через масштабирование)."""
    ax, ay = p["a"]
    bx, by = p["b"]
    dx, dy = bx - ax, by - ay
    cx, cy = e["c"]
    rx, ry = e["rx"], e["ry"]
    ux, uy = (ax - cx) / rx, (ay - cy) / ry
    vx, vy = dx / rx, dy / ry
    A = vx * vx + vy * vy
    if A < 1e-12:
        return []
    B = 2.0 * (ux * vx + uy * vy)
    C = ux * ux + uy * uy - 1.0
    disc = B * B - 4.0 * A * C
    if disc < -1e-9:
        return []
    sq = math.sqrt(max(0.0, disc))
    out = []
    for t in ((-B - sq) / (2.0 * A), (-B + sq) / (2.0 * A)):
        if p["t"] == "seg" and not (-1e-6 <= t <= 1.0 + 1e-6):
            continue
        out.append((ax + dx * t, ay + dy * t))
    return out


def _ix_circle_circle(e1, e2):
    x1, y1 = e1["c"]
    r1 = (e1["rx"] + e1["ry"]) / 2.0
    x2, y2 = e2["c"]
    r2 = (e2["rx"] + e2["ry"]) / 2.0
    dx, dy = x2 - x1, y2 - y1
    d = math.hypot(dx, dy)
    if d < 1e-9:
        return []
    if d > r1 + r2 + 1e-6 or d < abs(r1 - r2) - 1e-6:
        return []
    a = (r1 * r1 - r2 * r2 + d * d) / (2.0 * d)
    h = math.sqrt(max(0.0, r1 * r1 - a * a))
    xm, ym = x1 + a * dx / d, y1 + a * dy / d
    if h < 1e-6:
        return [(xm, ym)]
    ox, oy = -dy * h / d, dx * h / d
    return [(xm + ox, ym + oy), (xm - ox, ym - oy)]


def _ix_ell_ell(e1, e2):
    """Пересечение двух эллипсов/окружностей.

    Окружность-окружность — аналитически; в общем случае параметризуем первый
    эллипс и ищем смену знака неявного уравнения второго (бисекция).
    """
    if e1.get("circle") and e2.get("circle"):
        return _ix_circle_circle(e1, e2)
    c1, rx1, ry1 = e1["c"], e1["rx"], e1["ry"]
    c2, rx2, ry2 = e2["c"], e2["rx"], e2["ry"]

    def F(t):
        px = c1[0] + rx1 * math.cos(t)
        py = c1[1] + ry1 * math.sin(t)
        return ((px - c2[0]) / rx2) ** 2 + ((py - c2[1]) / ry2) ** 2 - 1.0

    N = 360
    vals = [F(2.0 * math.pi * i / N) for i in range(N + 1)]
    out = []
    for i in range(N):
        f0, f1 = vals[i], vals[i + 1]
        if f0 == 0.0:
            t = 2.0 * math.pi * i / N
        elif f0 * f1 < 0:
            lo, hi, flo = 2.0 * math.pi * i / N, 2.0 * math.pi * (i + 1) / N, f0
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                fm = F(mid)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            t = 0.5 * (lo + hi)
        else:
            continue
        out.append((c1[0] + rx1 * math.cos(t), c1[1] + ry1 * math.sin(t)))
    return out


def compute_intersections(objects):
    """Все точки пересечения нарисованных фигур (координаты холста)."""
    prims = geo_primitives(objects)
    pts = []
    for i in range(len(prims)):
        for j in range(i + 1, len(prims)):
            p, q = prims[i], prims[j]
            if p.get("id") is not None and p.get("id") == q.get("id"):
                continue          # стороны одной фигуры между собой не пересекаем
            if p["t"] in ("seg", "line") and q["t"] in ("seg", "line"):
                res = _ix_line_line(p, q)
            elif p["t"] in ("seg", "line") and q["t"] == "ell":
                res = _ix_line_ell(p, q)
            elif p["t"] == "ell" and q["t"] in ("seg", "line"):
                res = _ix_line_ell(q, p)
            else:
                res = _ix_ell_ell(p, q)
            pts.extend(res)
    unique = []
    for (x, y) in pts:
        dup = False
        for (ux, uy) in unique:
            if abs(x - ux) < 0.8 and abs(y - uy) < 0.8:
                dup = True
                break
        if not dup:
            unique.append((x, y))
    return unique


def collect_snap_targets(objects, intersections):
    """Точки для магнитной привязки: пересечения + вершины/концы/центры фигур."""
    pts = list(intersections)
    for o in objects:
        k = o["kind"]
        if k in ("segment", "arrow"):
            pts.append(tuple(o["p1"]))
            pts.append(tuple(o["p2"]))
        elif k == "rect":
            x1, y1 = o["p1"]
            x2, y2 = o["p2"]
            pts.extend([(x1, y1), (x2, y1), (x2, y2), (x1, y2)])
        elif k == "triangle":
            x1, y1 = o["p1"]
            x2, y2 = o["p2"]
            pts.extend([((x1 + x2) / 2.0, y1), (x1, y2), (x2, y2)])
        elif k == "ellipse":
            cx, cy, _rx, _ry = ellipse_params(o)
            pts.append((cx, cy))
        elif k == "vertex":
            pts.append((o["x"], o["y"]))
    return pts


# ================================================ графики функций (2D) ====
FUNCS = {
    "sin": math.sin, "cos": math.cos, "tan": math.tan,
    "asin": math.asin, "acos": math.acos, "atan": math.atan, "atan2": math.atan2,
    "sinh": math.sinh, "cosh": math.cosh, "tanh": math.tanh,
    "sqrt": math.sqrt, "abs": abs, "exp": math.exp,
    "log": math.log, "ln": math.log, "log10": math.log10, "log2": math.log2,
    "floor": math.floor, "ceil": math.ceil, "round": round,
    "sign": lambda v: (v > 0) - (v < 0),
    "min": min, "max": max, "pow": pow, "hypot": math.hypot,
    "radians": math.radians, "degrees": math.degrees, "factorial": math.factorial,
    "pi": math.pi, "e": math.e,
}
FUNC_GLOBALS = {"__builtins__": {}}


VAR_A_RE = re.compile(r"(?<![A-Za-z0-9_])a(?![A-Za-z0-9_])")
VAR_Y_RE = re.compile(r"(?<![A-Za-z0-9_])y(?![A-Za-z0-9_])")


def uses_param_a(expr):
    """Есть ли в формуле параметр a (отдельная переменная, а не буква в имени)."""
    return bool(VAR_A_RE.search(expr or ""))


def normalize_expr(s):
    """Приводит запись формулы к синтаксису Python.

    |x| -> abs(x), ^ -> **, десятичная запятая, неявное умножение:
    2x -> 2*x, 2a -> 2*a, 2(x+1) -> 2*(x+1), a(x-1) -> a*(x-1),
    (x+1)(x-1) -> (x+1)*(x-1), (x+1)y -> (x+1)*y.
    """
    s = s.strip()
    # модули: |x| + |y| -> abs(x) + abs(y)
    prev = None
    while prev != s:
        prev = s
        s = re.sub(r"\|([^|]+)\|", r"abs(\1)", s)
    for a, b in (("^", "**"), ("\u2212", "-"), ("\u2013", "-"),
                 ("\u00d7", "*"), ("\u00b7", "*"), ("\u00f7", "/")):
        s = s.replace(a, b)
    s = re.sub(r"(\d),(\d)", r"\1.\2", s)
    # число перед буквой/скобкой: 2x, 2pi, 2sin(x), 2(x+1); но не log2(x) и не 2e-3
    s = re.sub(r"(?<![A-Za-z0-9_.])(\d+(?:\.\d+)?)\s*(?=(?![eE][+\-]?\d)[A-Za-z(])",
               r"\1*", s)
    # переменные x, y, a перед скобкой: x(x-1), a(x+1), y(x)
    s = re.sub(r"(?<![A-Za-z0-9_])([xya])\s*(?=\()", r"\1*", s)
    # скобка перед переменной/скобкой/числом: (x+1)(x-1), (x+1)y, (x+1)2
    s = re.sub(r"\)\s*(?=[xya(0-9])", ")*", s)
    return s


def parse_plot_formula(expr):
    """Разбирает формулу графика.

    Возвращает (kind, code, uses_a, error):
      kind == "explicit" — обычная функция y = f(x);
      kind == "implicit" — неявное уравнение F(x, y) = 0:
        * есть знак '=': левая и правая части переносятся в left - right;
        * нет '=' но есть переменная y: выражение само считается F(x, y) = 0.
    """
    s = (expr or "").strip()
    uses_a = uses_param_a(s)
    if not s:
        return None, None, uses_a, "пустая формула"
    try:
        if "=" in s:
            parts = s.split("=")
            if len(parts) != 2 or not parts[0].strip() or not parts[1].strip():
                return None, None, uses_a, "ошибка записи"
            left, right = parts
            py = "(%s) - (%s)" % (normalize_expr(left), normalize_expr(right))
            code = compile(py, "<формула>", "eval")
            return "implicit", code, uses_a, None
        if VAR_Y_RE.search(s):
            code = compile(normalize_expr(s), "<формула>", "eval")
            return "implicit", code, uses_a, None
        code = compile(normalize_expr(s), "<формула>", "eval")
        return "explicit", code, uses_a, None
    except Exception as exc:
        return None, None, uses_a, str(exc)


def marching_squares_segments(code, ns, x_min, x_max, y_min, y_max, nx, ny):
    """Быстрый Marching Squares для изолинии F(x, y) = 0 на видимой сетке.

    Возвращает (segments, valid_count): segments — список отрезков
    ((x1, y1), (x2, y2)) в мировых координатах, valid_count — сколько узлов
    сетки удалось вычислить (0 — формула не вычисляется).
    """
    if nx < 1 or ny < 1 or x_max <= x_min or y_max <= y_min:
        return [], 0
    dx = (x_max - x_min) / float(nx)
    dy = (y_max - y_min) / float(ny)
    vals = []
    valid = 0
    eval_globals = FUNC_GLOBALS
    ns_loc = ns
    for j in range(ny + 1):
        y = y_min + j * dy
        ns_loc["y"] = y
        row = []
        for i in range(nx + 1):
            ns_loc["x"] = x_min + i * dx
            try:
                v = float(eval(code, eval_globals, ns_loc))
                if not math.isfinite(v):
                    v = float("nan")
                else:
                    valid += 1
            except Exception:
                v = float("nan")
            row.append(v)
        vals.append(row)
    if valid == 0:
        return [], 0
    segs = []
    for j in range(ny):
        row0 = vals[j]
        row1 = vals[j + 1]
        y0 = y_min + j * dy
        y1 = y0 + dy
        for i in range(nx):
            v00 = row0[i]
            v10 = row0[i + 1]
            v11 = row1[i + 1]
            v01 = row1[i]
            if v00 != v00 or v10 != v10 or v11 != v11 or v01 != v01:
                continue
            c0 = v00 >= 0.0
            c1 = v10 >= 0.0
            c2 = v11 >= 0.0
            c3 = v01 >= 0.0
            if c0 == c1 == c2 == c3:
                continue
            x0 = x_min + i * dx
            x1 = x0 + dx
            pts = {}
            # рёбра ячейки: 0 — низ, 1 — право, 2 — верх, 3 — лево
            if c0 != c1:
                t = v00 / (v00 - v10) if v00 != v10 else 0.5
                t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                pts[0] = (x0 + t * dx, y0)
            if c1 != c2:
                t = v10 / (v10 - v11) if v10 != v11 else 0.5
                t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                pts[1] = (x1, y0 + t * dy)
            if c3 != c2:
                t = v01 / (v01 - v11) if v01 != v11 else 0.5
                t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                pts[2] = (x0 + t * dx, y1)
            if c0 != c3:
                t = v00 / (v00 - v01) if v00 != v01 else 0.5
                t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                pts[3] = (x0, y0 + t * dy)
            if len(pts) == 2:
                keys = sorted(pts.keys())
                segs.append((pts[keys[0]], pts[keys[1]]))
            elif len(pts) == 4:
                # седловая ячейка: соединяем по знаку в центре
                center = 0.25 * (v00 + v10 + v11 + v01)
                if (center >= 0.0) == c0:
                    pairs = ((0, 1), (2, 3))
                else:
                    pairs = ((0, 3), (1, 2))
                for ea, eb in pairs:
                    if ea in pts and eb in pts:
                        segs.append((pts[ea], pts[eb]))
    return segs, valid


def _seg_seg_point(a, b, c, d):
    """Точка пересечения отрезков a-b и c-d (или None)."""
    ax, ay = a
    bx, by = b
    cx, cy = c
    dx, dy = d
    rx, ry = bx - ax, by - ay
    sx, sy = dx - cx, dy - cy
    den = rx * sy - ry * sx
    if abs(den) < 1e-12:
        return None
    qx, qy = cx - ax, cy - ay
    t = (qx * sy - qy * sx) / den
    u = (qx * ry - qy * rx) / den
    if -1e-7 <= t <= 1.0 + 1e-7 and -1e-7 <= u <= 1.0 + 1e-7:
        return (ax + t * rx, ay + t * ry)
    return None


def _segments_intersections(segs_a, segs_b, bounds):
    """Пересечения двух наборов отрезков с пространственным бакетингом."""
    if not segs_a or not segs_b:
        return []
    x_min, x_max, y_min, y_max = bounds
    if x_max <= x_min or y_max <= y_min:
        return []
    nx, ny = 32, 24
    cw = (x_max - x_min) / nx
    ch = (y_max - y_min) / ny
    buckets = {}
    for idx, (p, q) in enumerate(segs_b):
        px0, px1 = (p[0], q[0]) if p[0] <= q[0] else (q[0], p[0])
        py0, py1 = (p[1], q[1]) if p[1] <= q[1] else (q[1], p[1])
        i0 = int((px0 - x_min) / cw)
        i1 = int((px1 - x_min) / cw)
        j0 = int((py0 - y_min) / ch)
        j1 = int((py1 - y_min) / ch)
        i0 = 0 if i0 < 0 else (nx - 1 if i0 >= nx else i0)
        i1 = 0 if i1 < 0 else (nx - 1 if i1 >= nx else i1)
        j0 = 0 if j0 < 0 else (ny - 1 if j0 >= ny else j0)
        j1 = 0 if j1 < 0 else (ny - 1 if j1 >= ny else j1)
        for bi in range(i0, i1 + 1):
            for bj in range(j0, j1 + 1):
                buckets.setdefault((bi, bj), []).append(idx)
    out = []
    for a, b in segs_a:
        ax0, ax1 = (a[0], b[0]) if a[0] <= b[0] else (b[0], a[0])
        ay0, ay1 = (a[1], b[1]) if a[1] <= b[1] else (b[1], a[1])
        i0 = int((ax0 - x_min) / cw)
        i1 = int((ax1 - x_min) / cw)
        j0 = int((ay0 - y_min) / ch)
        j1 = int((ay1 - y_min) / ch)
        i0 = 0 if i0 < 0 else (nx - 1 if i0 >= nx else i0)
        i1 = 0 if i1 < 0 else (nx - 1 if i1 >= nx else i1)
        j0 = 0 if j0 < 0 else (ny - 1 if j0 >= ny else j0)
        j1 = 0 if j1 < 0 else (ny - 1 if j1 >= ny else j1)
        seen = set()
        for bi in range(i0, i1 + 1):
            for bj in range(j0, j1 + 1):
                for idx in buckets.get((bi, bj), ()):
                    if idx in seen:
                        continue
                    seen.add(idx)
                    sb = segs_b[idx]
                    pt = _seg_seg_point(a, b, sb[0], sb[1])
                    if pt is not None:
                        out.append(pt)
    return out


def nice_step(raw):
    """Красивый шаг сетки (1, 2, 5, 10, 20, ...)."""
    if raw <= 0:
        return 1.0
    mag = 10.0 ** math.floor(math.log10(raw))
    for m in (1.0, 2.0, 5.0, 10.0):
        if m * mag >= raw:
            return m * mag
    return 10.0 * mag


def fmt_num(v):
    if abs(v) < 1e-10:
        return "0"
    if abs(v) >= 1e6 or abs(v) < 1e-4:
        return "%.2g" % v
    r = round(v, 4)
    if abs(r - round(r)) < 1e-9:
        return str(int(round(r)))
    return ("%.4f" % r).rstrip("0").rstrip(".")


def _bisect_root(fn, a, b, fa, fb):
    """Корень на отрезке [a, b] с разными знаками; None, если это полюс/разрыв."""
    for _ in range(60):
        m = 0.5 * (a + b)
        fm = fn(m)
        if fm is None:
            return None
        if fm == 0.0:
            return m
        if (fa > 0) == (fm > 0):
            a, fa = m, fm
        else:
            b, fb = m, fm
    x = 0.5 * (a + b)
    fv = fn(x)
    if fv is None or abs(fv) > 1e-3:
        return None
    return x


# =============================================================== доска ===
class Board:
    def __init__(self, root, save_path=SAVE_FILE):
        self.root = root
        self.save_path = save_path

        # состояние 2D-доски
        self.objects = []
        self.next_id = 1
        self.counters = {"num": 1, "alpha": 0}
        self.tool = "marker"
        self.color = COLORS[0][0]
        self.width = THICKNESS[1][0]
        self.grid_mode = "cells"
        self.label_mode = "num"       # num | alpha
        self.edge_arrow = False
        self.intersections = []
        self.snap_pts = []
        self.undo_stack = []
        self.redo_stack = []
        self.dirty = False

        # камера обычной доски: мировая точка (cam_x, cam_y) — в центре холста,
        # cam_k — масштаб (пикселей на мировую единицу)
        self.cam_x = 0.0
        self.cam_y = 0.0
        self.cam_k = 1.0
        # только что нарисованная фигура (id) — «активная», её можно перетаскивать
        self.active_id = None
        self._move = None
        self._pan_drag = None
        self._pan_job = None          # отложенная полная перерисовка при панораме доски

        # кэши вставленных картинок: id -> PIL.Image и (id, w, h) -> PhotoImage
        self._img_cache = {}
        self._photo_cache = {}

        # вид: доска ("board") или графики функций ("plot")
        self.view = "board"
        self.func_next_id = 0
        self.funcs = [
            {"id": self._new_func_id(), "expr": "x**2 - 4", "color": FUNC_PALETTE[0]},
            {"id": self._new_func_id(), "expr": "2*x + 1", "color": FUNC_PALETTE[1]},
        ]
        self.plot_scale = 46.0
        self.plot_cx = 0.0
        self.plot_cy = 0.0
        self.plot_show_ix = True
        self.plot_points = []
        self.plot_errors = []
        self._plot_job = None
        self._plot_drag = None
        self.func_rows = {}

        # параметр a для формул с параметром: ползунок + анимация
        self.param_a = 1.0
        self._anim_job = None
        self._anim_dir = 1
        self._param_syncing = False
        self._param_fast_until = 0.0

        # временное состояние мыши
        self._p1 = None
        self._p2 = None
        self._stroke = None
        self._stroke_item = None
        self._eraser_undo = False
        self._edge_from = None
        self._grid_job = None

        self._build_ui()
        self._bind_keys()
        self.load()
        self._apply_state_to_ui()
        self.refresh()

    # ------------------------------------------------------------- UI ---
    def _build_ui(self):
        r = self.root
        r.title(BOARD_TITLE)
        r.configure(bg=BG_APP)
        sw, sh = r.winfo_screenwidth(), r.winfo_screenheight()
        w, h = int(sw * 0.92), int(sh * 0.88)
        r.geometry("%dx%d+%d+%d" % (w, h, (sw - w) // 2, max(0, (sh - h) // 2 - 20)))
        r.minsize(1000, 640)

        # --- верхняя панель
        top = tk.Frame(r, bg=PANEL, height=44)
        top.pack(fill="x", side="top")
        top.pack_propagate(False)

        tk.Label(top, text="Доска · математика и графы", bg=PANEL, fg=FG,
                 font=("Segoe UI", 11, "bold")).pack(side="left", padx=14)

        self.grid_btn = self._btn(top, "Фон: Клетка", self.cycle_grid)
        self.grid_btn.pack(side="left", padx=(10, 0))
        self._btn(top, "Отменить", self.undo).pack(side="left", padx=(16, 0))
        self._btn(top, "Вернуть", self.redo).pack(side="left", padx=(4, 0))
        self._btn(top, "Очистить", self.clear).pack(side="left", padx=(4, 0))
        self._btn(top, "Сохранить", self.save).pack(side="left", padx=(4, 0))
        self.paste_btn = self._btn(top, "Вставить (Ctrl+V)", self.paste_from_clipboard)
        self.paste_btn.pack(side="left", padx=(4, 0))

        self.status_lbl = tk.Label(top, text="", bg=PANEL, fg=MUTED,
                                   font=("Segoe UI", 9))
        self.status_lbl.pack(side="right", padx=14)

        # --- нижняя подсказка
        bottom = tk.Frame(r, bg=PANEL, height=24)
        bottom.pack(fill="x", side="bottom")
        bottom.pack_propagate(False)
        self.hint_lbl = tk.Label(bottom, text="", bg=PANEL, fg=MUTED,
                                 font=("Segoe UI", 8))
        self.hint_lbl.pack(side="left", padx=12)

        # --- тело: инструменты слева, графики справа, холст по центру
        body = tk.Frame(r, bg=BG_APP)
        body.pack(fill="both", expand=True)

        panel = tk.Frame(body, bg=PANEL, width=168)
        panel.pack(side="left", fill="y")
        panel.pack_propagate(False)

        def section(text):
            tk.Label(panel, text=text, bg=PANEL, fg=HDR, font=("Segoe UI", 8, "bold"),
                     anchor="w").pack(fill="x", padx=12, pady=(12, 4))

        section("ИНСТРУМЕНТЫ")
        self.tool_btns = {}
        for key, label in TOOLS:
            b = self._btn(panel, label, lambda k=key: self.set_tool(k))
            b.pack(fill="x", padx=8, pady=1)
            self.tool_btns[key] = b

        section("ЦВЕТ")
        colors_row = tk.Frame(panel, bg=PANEL)
        colors_row.pack(fill="x", padx=8, pady=(2, 0))
        self.color_frames = {}
        for color, key in COLORS:
            f = tk.Frame(colors_row, bg=color, width=25, height=25, cursor="hand2",
                         highlightthickness=0, highlightbackground="#ffffff")
            f.pack(side="left", padx=3)
            f.pack_propagate(False)
            f.bind("<Button-1>", lambda e, c=color: self.set_color(c))
            self.color_frames[color] = f

        section("ТОЛЩИНА")
        self.width_btns = {}
        for width, label in THICKNESS:
            b = self._btn(panel, label, lambda w=width: self.set_width(w))
            b.pack(fill="x", padx=8, pady=1)
            self.width_btns[width] = b

        section("ГРАФ")
        self.label_btn = self._btn(panel, "Подписи: 1,2,3", self.toggle_labels)
        self.label_btn.pack(fill="x", padx=8, pady=1)
        self.edge_btn = self._btn(panel, "Ребро: линия", self.toggle_edge_arrow)
        self.edge_btn.pack(fill="x", padx=8, pady=1)

        # --- правая панель: графики функций
        self._build_plot_panel(body)

        # --- холст
        self.canvas = tk.Canvas(body, bg=CANVAS_BG[self.grid_mode],
                                highlightthickness=0, bd=0)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.canvas.bind("<Button-1>", self.on_press)
        self.canvas.bind("<B1-Motion>", self.on_motion)
        self.canvas.bind("<ButtonRelease-1>", self.on_release)
        self.canvas.bind("<Button-2>", self.on_mpress)
        self.canvas.bind("<B2-Motion>", self.on_mmotion)
        self.canvas.bind("<ButtonRelease-2>", self.on_mrelease)
        self.canvas.bind("<Button-3>", self.on_rpress)
        self.canvas.bind("<B3-Motion>", self.on_rmotion)
        self.canvas.bind("<ButtonRelease-3>", self.on_rrelease)
        # колесо — через bind_all, чтобы работало независимо от фокуса (Windows)
        self.root.bind_all("<MouseWheel>", self.on_wheel)
        self.canvas.bind("<Configure>", self._on_resize)

        self._rebuild_func_rows()
        self.set_tool("marker")
        self.set_color(self.color)
        self.set_width(self.width)
        self._update_hint()

    def _build_plot_panel(self, body):
        right = self.right = tk.Frame(body, bg=PANEL, width=296)
        right.pack(side="right", fill="y")
        right.pack_propagate(False)

        tk.Label(right, text="ГРАФИКИ ФУНКЦИЙ", bg=PANEL, fg=HDR,
                 font=("Segoe UI", 8, "bold"), anchor="w").pack(fill="x", padx=12, pady=(12, 2))
        tk.Label(right, text="Примеры: x**2 - 4 · a*x + 2 · sin(x) · 2x^2 · |x| + |y| = 4 · "
                              "x^2 + y^2 = 25 · (x - a)^2 + y^2 = 9",
                 bg=PANEL, fg=MUTED, font=("Segoe UI", 8), justify="left",
                 wraplength=268, anchor="w").pack(fill="x", padx=12)

        self.func_box = tk.Frame(right, bg=PANEL)
        self.func_box.pack(fill="x", padx=4, pady=(6, 2))

        # --- компактный ползунок параметра a (появляется, если в формулах есть a)
        self.param_box = tk.Frame(right, bg=PANEL)
        head = tk.Frame(self.param_box, bg=PANEL)
        head.pack(fill="x", padx=2)
        tk.Label(head, text="ПАРАМЕТР a", bg=PANEL, fg=HDR,
                 font=("Segoe UI", 8, "bold"), anchor="w").pack(side="left")
        self.param_play_btn = tk.Button(head, text="▶", width=2, command=self.toggle_param_anim,
                                        bg=BTN, fg=FG, activebackground=ACCENT,
                                        activeforeground="#ffffff", relief="flat", bd=0,
                                        highlightthickness=0, cursor="hand2",
                                        font=("Segoe UI", 9))
        self.param_play_btn.pack(side="right")
        self.param_entry = tk.Entry(head, width=7, bg="#242832", fg=FG, insertbackground=FG,
                                    relief="flat", bd=0, highlightthickness=1,
                                    highlightbackground="#2e3340", highlightcolor=ACCENT,
                                    font=("Consolas", 10), justify="right")
        self.param_entry.pack(side="right", padx=(0, 4), ipady=1)
        self.param_entry.bind("<Return>", lambda e: self._param_from_entry())
        self.param_entry.bind("<FocusOut>", lambda e: self._param_from_entry())
        tk.Label(head, text="a =", bg=PANEL, fg=MUTED,
                 font=("Consolas", 9)).pack(side="right", padx=(0, 3))
        self.param_scale = tk.Scale(self.param_box, from_=-10.0, to=10.0, resolution=0.1,
                                    orient="horizontal", showvalue=False, length=220,
                                    bg=PANEL, fg=FG, troughcolor="#242832",
                                    activebackground=ACCENT, highlightthickness=0,
                                    bd=0, sliderrelief="flat", command=self._on_param_scale)
        self.param_scale.pack(fill="x", padx=2, pady=(2, 0))

        self.add_func_btn = self._btn(right, "+ Добавить функцию", self.add_func)
        self.add_func_btn.pack(fill="x", padx=8, pady=2)
        self.plot_ix_btn = self._btn(right, "Точки пересечения: вкл", self.toggle_plot_ix)
        self.plot_ix_btn.pack(fill="x", padx=8, pady=2)
        self.plot_toggle_btn = self._btn(right, "Показать графики", self.toggle_plot_view)
        self.plot_toggle_btn.pack(fill="x", padx=8, pady=2)
        self._btn(right, "Сброс масштаба", self.reset_plot_view).pack(fill="x", padx=8, pady=2)

        self.plot_info = tk.Label(right, text="", bg=PANEL, fg=MUTED, font=("Segoe UI", 8),
                                  justify="left", wraplength=268, anchor="w")
        self.plot_info.pack(fill="x", padx=12, pady=(8, 0))

    def _btn(self, parent, text, cmd):
        return tk.Button(parent, text=text, command=cmd, bg=BTN, fg=FG,
                         activebackground=ACCENT, activeforeground="#ffffff",
                         relief="flat", bd=0, highlightthickness=0,
                         font=("Segoe UI", 9), anchor="w", padx=10, pady=4,
                         cursor="hand2")

    def _bind_keys(self):
        r = self.root

        def guarded(fn):
            def handler(_event=None):
                if self._typing():
                    return None
                return fn()
            return handler

        r.bind_all("<Control-z>", guarded(self.undo))
        r.bind_all("<Control-Z>", guarded(self.undo))
        r.bind_all("<Control-y>", guarded(self.redo))
        r.bind_all("<Control-Y>", guarded(self.redo))
        r.bind_all("<Control-Shift-Z>", guarded(self.redo))
        r.bind_all("<Control-s>", guarded(self.save))
        for i, (_, key) in enumerate(COLORS):
            r.bind_all(str(i + 1), guarded(lambda c=i: self.set_color(COLORS[c][0])))
        r.bind_all("e", guarded(lambda: self.set_tool("eraser")))
        r.bind_all("E", guarded(lambda: self.set_tool("eraser")))
        r.bind_all("b", guarded(lambda: self.set_tool("marker")))
        r.bind_all("B", guarded(lambda: self.set_tool("marker")))
        r.bind_all("g", guarded(self.cycle_grid))
        r.bind_all("G", guarded(self.cycle_grid))
        # Enter / Esc — закрепить активную фигуру
        r.bind_all("<Return>", guarded(self._confirm_active))
        r.bind_all("<KP_Enter>", guarded(self._confirm_active))
        r.bind_all("<Escape>", guarded(self._confirm_active))
        # Ctrl+V — вставить картинку/скриншот из буфера обмена
        r.bind_all("<Control-v>", guarded(self.paste_from_clipboard))
        r.bind_all("<Control-V>", guarded(self.paste_from_clipboard))
        r.protocol("WM_DELETE_WINDOW", self.on_close)

    def _typing(self):
        try:
            w = self.root.focus_get()
        except Exception:
            w = None
        return isinstance(w, (tk.Entry, tk.Text))

    # ------------------------------------------------ панель графиков ---
    def _rebuild_func_rows(self, sync=True):
        if sync:
            self._sync_funcs_from_ui()
        for w in self.func_box.winfo_children():
            w.destroy()
        self.func_rows = {}
        for f in self.funcs:
            fid = f["id"]
            row = tk.Frame(self.func_box, bg=PANEL)
            row.pack(fill="x", padx=4, pady=2)

            sw = tk.Button(row, bg=f["color"], activebackground=f["color"],
                           width=2, height=1, relief="flat", bd=0, highlightthickness=0,
                           cursor="hand2", command=lambda i=fid: self._cycle_func_color(i))
            sw.pack(side="left")

            ent = tk.Entry(row, bg="#242832", fg=FG, insertbackground=FG, relief="flat",
                           bd=0, highlightthickness=1, highlightbackground="#2e3340",
                           highlightcolor=ACCENT, font=("Consolas", 10))
            ent.insert(0, f.get("expr", ""))
            ent.pack(side="left", fill="x", expand=True, padx=4, ipady=2)
            ent.bind("<KeyRelease>", lambda e: self._on_func_key())
            ent.bind("<Return>", lambda e: self._func_enter())
            ent.bind("<FocusOut>", lambda e: self._sync_funcs_from_ui())

            xb = tk.Button(row, text="×", command=lambda i=fid: self.remove_func(i),
                           bg=BTN, fg=MUTED, activebackground="#5a2a2a",
                           activeforeground="#ffffff", relief="flat", bd=0,
                           highlightthickness=0, width=2, cursor="hand2",
                           font=("Segoe UI", 9))
            xb.pack(side="left")

            self.func_rows[fid] = {"entry": ent, "swatch": sw, "frame": row}

    def _sync_funcs_from_ui(self):
        for f in self.funcs:
            w = self.func_rows.get(f["id"])
            if w is not None:
                try:
                    f["expr"] = w["entry"].get()
                except Exception:
                    pass
        self._update_param_visibility()

    def _fmt_param(self, value=None):
        v = self.param_a if value is None else value
        if abs(v) < 0.00005:
            v = 0.0
        s = ("%.4f" % v).rstrip("0").rstrip(".")
        return s or "0"

    def _apply_param_ui(self):
        """Синхронизирует ползунок и поле ввода с текущим значением a."""
        self._param_syncing = True
        try:
            self.param_scale.set(self.param_a)
            self.param_entry.delete(0, "end")
            self.param_entry.insert(0, self._fmt_param())
        finally:
            self._param_syncing = False

    def _update_param_visibility(self):
        need = any(uses_param_a(f.get("expr", "")) for f in self.funcs)
        if need:
            if self.param_box.winfo_manager() != "pack":
                self.param_box.pack(fill="x", padx=8, pady=(6, 2), before=self.add_func_btn)
            self._apply_param_ui()
        else:
            if self._anim_job is not None:
                self._stop_param_anim()
            if self.param_box.winfo_manager() == "pack":
                self.param_box.pack_forget()

    def _set_param_value(self, value, update_scale=True, update_entry=True):
        try:
            v = float(value)
        except Exception:
            return
        if not math.isfinite(v):
            return
        v = max(-10.0, min(10.0, v))
        self.param_a = v
        self._param_fast_until = time.monotonic() + 0.3
        self._param_syncing = True
        try:
            if update_scale:
                self.param_scale.set(v)
            if update_entry:
                self.param_entry.delete(0, "end")
                self.param_entry.insert(0, self._fmt_param(v))
        finally:
            self._param_syncing = False
        self.dirty = True
        if self.view == "plot":
            self.redraw_plot()

    def _on_param_scale(self, value):
        if self._param_syncing:
            return
        self._set_param_value(value, update_scale=False, update_entry=True)

    def _param_from_entry(self):
        txt = self.param_entry.get().strip().replace(",", ".")
        try:
            v = float(txt)
        except Exception:
            self._apply_param_ui()
            return
        self._set_param_value(v, update_scale=True, update_entry=True)

    def toggle_param_anim(self):
        if self._anim_job is not None:
            self._stop_param_anim()
            return
        self._anim_dir = 1 if self.param_a < 10.0 else -1
        self.param_play_btn.configure(text="⏸")
        self._anim_job = self.root.after(50, self._param_anim_tick)

    def _stop_param_anim(self):
        if self._anim_job is not None:
            try:
                self.root.after_cancel(self._anim_job)
            except Exception:
                pass
            self._anim_job = None
        try:
            self.param_play_btn.configure(text="▶")
        except Exception:
            pass

    def _param_anim_tick(self):
        self._anim_job = None
        if self.view != "plot" or self.param_box.winfo_manager() != "pack":
            self._stop_param_anim()
            return
        v = self.param_a + 0.1 * self._anim_dir
        if v > 10.0 + 1e-9:
            v = 10.0
            self._anim_dir = -1
        elif v < -10.0 - 1e-9:
            v = -10.0
            self._anim_dir = 1
        self._set_param_value(v, update_scale=True, update_entry=True)
        self._anim_job = self.root.after(50, self._param_anim_tick)

    def _on_func_key(self):
        self._sync_funcs_from_ui()
        self.dirty = True
        if self.view == "plot":
            self._plot_debounce()

    def _func_enter(self):
        self._sync_funcs_from_ui()
        if any((f.get("expr") or "").strip() for f in self.funcs):
            self.show_view("plot")

    def _cycle_func_color(self, fid):
        for f in self.funcs:
            if f["id"] == fid:
                col = f.get("color", FUNC_PALETTE[0])
                idx = FUNC_PALETTE.index(col) if col in FUNC_PALETTE else -1
                f["color"] = FUNC_PALETTE[(idx + 1) % len(FUNC_PALETTE)]
                w = self.func_rows.get(fid)
                if w is not None:
                    w["swatch"].configure(bg=f["color"], activebackground=f["color"])
                self.dirty = True
                if self.view == "plot":
                    self.redraw_plot()
                return

    def add_func(self):
        self._sync_funcs_from_ui()
        fid = self._new_func_id()
        self.funcs.append({"id": fid, "expr": "",
                           "color": FUNC_PALETTE[len(self.funcs) % len(FUNC_PALETTE)]})
        self._rebuild_func_rows()
        self.dirty = True
        w = self.func_rows.get(fid)
        if w is not None:
            w["entry"].focus_set()

    def remove_func(self, fid):
        self._sync_funcs_from_ui()
        self.funcs = [f for f in self.funcs if f["id"] != fid]
        self._rebuild_func_rows()
        self.dirty = True
        if self.view == "plot":
            self.redraw_plot()

    def toggle_plot_ix(self):
        self.plot_show_ix = not self.plot_show_ix
        self.plot_ix_btn.configure(text="Точки пересечения: вкл" if self.plot_show_ix
                                   else "Точки пересечения: выкл")
        self.dirty = True
        if self.view == "plot":
            self.redraw_plot()

    def toggle_plot_view(self):
        self.show_view("board" if self.view == "plot" else "plot")

    def reset_plot_view(self):
        self.plot_scale = 46.0
        self.plot_cx = 0.0
        self.plot_cy = 0.0
        if self.view == "plot":
            self.redraw_plot()

    def show_view(self, view):
        # сбрасываем незавершённые отложенные перерисовки панорамы
        self._cancel_pan_job()
        if self._plot_job:
            try:
                self.root.after_cancel(self._plot_job)
            except Exception:
                pass
            self._plot_job = None
        self._pan_drag = None
        self._plot_drag = None
        if view != "plot":
            self._stop_param_anim()
        if view == "plot":
            if self.active_id is not None:
                self.bake_active()
            self._sync_funcs_from_ui()
            self._update_param_visibility()
        self.view = view
        self.plot_toggle_btn.configure(text="Вернуться к доске" if view == "plot"
                                       else "Показать графики")
        self._update_hint()
        self.refresh()

    def _plot_info_default(self):
        if self.plot_errors:
            self.plot_info.configure(text="\n".join(self.plot_errors[:4]), fg="#ffb454")
        else:
            self.plot_info.configure(
                text="Колесо мыши — масштаб, перетаскивание мышью — сдвиг.\n"
                     "Жёлтые точки — пересечения графиков между собой и с осями.",
                fg=MUTED)

    # ------------------------------------------------------- настройки ---
    def _tool_cursor(self):
        return {"marker": "pencil", "eraser": "dotbox"}.get(self.tool, "crosshair")

    def set_tool(self, tool):
        # выбор любого инструмента закрепляет активную фигуру
        if self.active_id is not None:
            self.bake_active()
        was_plot = self.view == "plot"
        if was_plot:
            self._stop_param_anim()
            self.view = "board"
            self.plot_toggle_btn.configure(text="Показать графики")
            self._update_hint()
        self.tool = tool
        for key, btn in self.tool_btns.items():
            active = key == tool
            btn.configure(bg=ACCENT if active else BTN,
                          fg="#ffffff" if active else FG)
        self.canvas.configure(cursor=self._tool_cursor())
        if was_plot:
            self.refresh()

    def set_color(self, color):
        self.color = color
        for c, frame in self.color_frames.items():
            frame.configure(highlightthickness=2 if c == color else 0)
        if self.tool == "eraser":
            self.set_tool("marker")

    def set_width(self, width):
        self.width = width
        for w, btn in self.width_btns.items():
            active = w == width
            btn.configure(bg=ACCENT if active else BTN,
                          fg="#ffffff" if active else FG)

    def toggle_labels(self):
        self.label_mode = "alpha" if self.label_mode == "num" else "num"
        self.label_btn.configure(
            text="Подписи: A,B,C" if self.label_mode == "alpha" else "Подписи: 1,2,3")

    def toggle_edge_arrow(self):
        self.edge_arrow = not self.edge_arrow
        self.edge_btn.configure(
            text="Ребро: стрелка" if self.edge_arrow else "Ребро: линия")

    def cycle_grid(self):
        if self.view == "plot":
            self.show_view("board")
        order = ["dark", "cells", "coords"]
        self.grid_mode = order[(order.index(self.grid_mode) + 1) % len(order)]
        self.grid_btn.configure(text="Фон: " + GRID_NAMES[self.grid_mode])
        self.redraw_board()
        self.dirty = True

    def status(self, text):
        self.status_lbl.configure(text=text)

    def _update_hint(self):
        if self.view == "plot":
            txt = ("Графики: колесо мыши — масштаб · перетаскивание (ЛКМ/ПКМ/СКМ) — сдвиг · "
                   "наведите на жёлтую точку — её координаты · Enter в поле — построить · "
                   "a в формуле — ползунок параметра · F(x,y)=0 — неявная кривая")
        else:
            txt = ("Shift — ровные углы · 1–5 — цвет · E — ластик · B — маркер · G — фон · "
                   "СКМ — сдвиг · колесо — масштаб · Ctrl+V — картинка из буфера · "
                   "жёлтые точки — пересечения · новая фигура: тяните мышкой, Enter/Esc или клик мимо — закрепить")
        self.hint_lbl.configure(text=txt)

    def _apply_state_to_ui(self):
        self.grid_btn.configure(text="Фон: " + GRID_NAMES.get(self.grid_mode, "Клетка"))
        self.label_btn.configure(
            text="Подписи: A,B,C" if self.label_mode == "alpha" else "Подписи: 1,2,3")
        self.edge_btn.configure(
            text="Ребро: стрелка" if self.edge_arrow else "Ребро: линия")
        self.plot_ix_btn.configure(
            text="Точки пересечения: вкл" if self.plot_show_ix
            else "Точки пересечения: выкл")
        self.plot_toggle_btn.configure(
            text="Вернуться к доске" if self.view == "plot" else "Показать графики")
        self._rebuild_func_rows(sync=False)
        self._apply_param_ui()
        self._update_param_visibility()
        self._update_hint()

    # ------------------------------------------------------- отрисовка ---
    def _on_resize(self, _event=None):
        if self._grid_job:
            try:
                self.root.after_cancel(self._grid_job)
            except Exception:
                pass
        self._grid_job = self.root.after(90, self.refresh)

    def refresh(self):
        self._grid_job = None
        if self.view == "plot":
            self.redraw_plot()
        else:
            self.draw_grid()
            self.redraw()

    def redraw_board(self):
        self.draw_grid()
        self.redraw()

    def draw_grid(self, _event=None):
        self._grid_job = None
        c = self.canvas
        c.delete("all")          # в т.ч. элементы вида «графики» при возврате на доску
        w = max(c.winfo_width(), 2)
        h = max(c.winfo_height(), 2)
        c.configure(bg=CANVAS_BG[self.grid_mode])

        # сетка живёт в мировых координатах и движется/масштабируется вместе с камерой
        cx, cy = w / 2.0, h / 2.0
        k = self.cam_k

        if self.grid_mode in ("cells", "coords"):
            base = 26.0 if self.grid_mode == "cells" else 40.0
            fill = GRID_LINE if self.grid_mode == "cells" else GRID_SOFT
            step = base
            while step * k < 10.0:      # при сильном отдалении прореживаем сетку
                step *= 2.0
            n0 = int(math.floor((self.cam_x - cx / k) / step))
            n1 = int(math.ceil((self.cam_x + cx / k) / step))
            for n in range(n0, n1 + 1):
                x = cx + (n * step - self.cam_x) * k
                c.create_line(x, 0, x, h, fill=fill, tags="grid")
            n0 = int(math.floor((self.cam_y - cy / k) / step))
            n1 = int(math.ceil((self.cam_y + cy / k) / step))
            for n in range(n0, n1 + 1):
                y = cy + (n * step - self.cam_y) * k
                c.create_line(0, y, w, y, fill=fill, tags="grid")

        if self.grid_mode == "coords":
            # оси координат — в мировом начале (0, 0)
            ax, ay = cx + (0.0 - self.cam_x) * k, cy + (0.0 - self.cam_y) * k
            if 0 <= ay <= h:
                c.create_line(0, ay, w - 2, ay, fill=AXIS, width=2, tags="grid")
                c.create_line(w - 16, ay, w - 2, ay, fill=AXIS, width=2,
                              arrow=tk.LAST, tags="grid")
                c.create_text(w - 22, ay - 12, text="x", fill="#8b93a1",
                              font=("Segoe UI", 9, "italic"), tags="grid")
            if 0 <= ax <= w:
                c.create_line(ax, 0, ax, h, fill=AXIS, width=2, tags="grid")
                c.create_line(ax, 16, ax, 2, fill=AXIS, width=2,
                              arrow=tk.LAST, tags="grid")
                c.create_text(ax + 12, 12, text="y", fill="#8b93a1",
                              font=("Segoe UI", 9, "italic"), tags="grid")
        c.tag_lower("grid")

    # ------------------------------------------------------- камера ---
    def w2s(self, p):
        """Мировые координаты -> экранные пиксели холста."""
        w = max(self.canvas.winfo_width(), 2)
        h = max(self.canvas.winfo_height(), 2)
        return (w / 2.0 + (p[0] - self.cam_x) * self.cam_k,
                h / 2.0 + (p[1] - self.cam_y) * self.cam_k)

    def s2w(self, x, y):
        """Экранные пиксели холста -> мировые координаты."""
        w = max(self.canvas.winfo_width(), 2)
        h = max(self.canvas.winfo_height(), 2)
        return (self.cam_x + (x - w / 2.0) / self.cam_k,
                self.cam_y + (y - h / 2.0) / self.cam_k)

    def reset_camera(self):
        self.cam_x = 0.0
        self.cam_y = 0.0
        self.cam_k = 1.0
        if self.view == "board":
            self.redraw_board()

    def _arrowshape(self):
        k = self.cam_k
        return (max(8, int(round(14 * k))), max(9, int(round(16 * k))),
                max(3, int(round(6 * k))))

    # ------------------------------------------------------ рисование ---
    def by_id(self, oid):
        for obj in self.objects:
            if obj.get("id") == oid:
                return obj
        return None

    def redraw(self):
        c = self.canvas
        c.delete("obj")
        c.delete("preview")
        c.delete("snap")
        # пересчёт пересечений и точек привязки; активная (перемещаемая) фигура
        # пока не участвует — пересечения с ней появятся после закрепления
        if self.active_id is not None:
            base = [o for o in self.objects if o.get("id") != self.active_id]
        else:
            base = self.objects
        self.intersections = compute_intersections(base)
        self.snap_pts = collect_snap_targets(base, self.intersections)
        shapes = [o for o in self.objects if o["kind"] == "stroke" or
                  o["kind"] in ("segment", "line", "arrow", "ellipse", "triangle", "rect")]
        edges = [o for o in self.objects if o["kind"] == "edge"]
        vertices = [o for o in self.objects if o["kind"] == "vertex"]
        # вставленные картинки — на нижнем слое, под всеми линиями и маркерами
        for obj in self.objects:
            if obj["kind"] == "image":
                self._draw_image(obj)
        for obj in shapes:
            self._draw_shape(obj, final=True)
        for obj in edges:
            self._draw_edge(obj, final=True)
        # яркие точки пересечения фигур — поверх линий
        ix_r = max(2.4, min(8.0, 4.5 * self.cam_k))
        for (wx, wy) in self.intersections:
            x, y = self.w2s((wx, wy))
            c.create_oval(x - ix_r, y - ix_r, x + ix_r, y + ix_r, fill=IX_COLOR,
                          outline="#15181e", width=1.2, tags="obj")
        for obj in vertices:
            self._draw_vertex(obj, final=True)
        self._draw_active_frame()

    def _draw_active_frame(self):
        """Тонкая пунктирная рамка вокруг только что нарисованной (активной) фигуры."""
        obj = self._active_obj()
        if obj is None:
            return
        pts = [self.w2s(p) for p in self._shape_key_points(obj)]
        if not pts:
            return
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        pad = 8.0
        x1, y1 = min(xs) - pad, min(ys) - pad
        x2, y2 = max(xs) + pad, max(ys) + pad
        c = self.canvas
        c.create_rectangle(x1, y1, x2, y2, outline=ACCENT, width=1.4,
                           dash=(5, 3), tags="obj")
        is_image = obj.get("kind") == "image"
        for i, (hx, hy) in enumerate(((x1, y1), (x2, y1), (x2, y2), (x1, y2))):
            if is_image and i == 2:
                # правый нижний уголок вставленной картинки — за него тянем масштаб
                c.create_rectangle(hx - 4.5, hy - 4.5, hx + 4.5, hy + 4.5, fill=ACCENT,
                                   outline="#ffffff", width=1.2, tags="obj")
            else:
                c.create_oval(hx - 2.8, hy - 2.8, hx + 2.8, hy + 2.8, fill="#ffffff",
                              outline=ACCENT, width=1.2, tags="obj")

    # --------------------------------------------- вставка картинок ---
    def _get_pil_image(self, obj):
        """Декодирует PNG из base64 (кэшируется по id объекта)."""
        if not PIL_OK:
            return None
        oid = obj.get("id")
        img = self._img_cache.get(oid)
        if img is None:
            try:
                raw = base64.b64decode(obj.get("data", ""))
                img = Image.open(io.BytesIO(raw))
                img.load()
                if img.mode not in ("RGB", "RGBA"):
                    img = img.convert("RGBA")
            except Exception:
                img = None
            if img is not None:
                if len(self._img_cache) > 40:
                    self._img_cache.clear()
                self._img_cache[oid] = img
        return img

    def _get_photo(self, obj, sw, sh):
        """PhotoImage нужного экранного размера (кэш по id и размеру)."""
        key = (obj.get("id"), sw, sh)
        ph = self._photo_cache.get(key)
        if ph is not None:
            return ph
        img = self._get_pil_image(obj)
        if img is None:
            return None
        try:
            resample = getattr(Image, "Resampling", Image)
            method = resample.LANCZOS if sw < img.width else resample.BILINEAR
            resized = img.resize((sw, sh), method)
            ph = ImageTk.PhotoImage(resized)
        except Exception:
            return None
        if len(self._photo_cache) > 32:
            for old_key in list(self._photo_cache.keys())[:16]:
                self._photo_cache.pop(old_key, None)
        self._photo_cache[key] = ph
        return ph

    def _draw_image(self, obj, tags="obj"):
        """Рисует картинку в мировых координатах (масштабируется камерой)."""
        if not PIL_OK:
            return None
        c = self.canvas
        k = self.cam_k
        sw = max(1, int(round(obj["w"] * k)))
        sh = max(1, int(round(obj["h"] * k)))
        # защита от гигантских PhotoImage при сильном зуме
        cap = 1800
        if max(sw, sh) > cap:
            f = cap / float(max(sw, sh))
            sw = max(1, int(round(sw * f)))
            sh = max(1, int(round(sh * f)))
        x, y = self.w2s((obj["cx"], obj["cy"]))
        ph = self._get_photo(obj, sw, sh)
        if ph is None:
            return c.create_rectangle(x - sw / 2.0, y - sh / 2.0, x + sw / 2.0, y + sh / 2.0,
                                      outline=MUTED, dash=(4, 3), tags=tags)
        return c.create_image(x, y, image=ph, anchor="center", tags=tags)

    def _draw_stroke(self, points, color, width, tags="obj", smooth=True):
        c = self.canvas
        sw = max(1.0, width * self.cam_k)
        screen = [self.w2s(p) for p in points]
        if len(screen) == 1:
            x, y = screen[0]
            r = max(sw / 2.0, 1.5)
            return c.create_oval(x - r, y - r, x + r, y + r, fill=color,
                                 outline=color, tags=tags)
        flat = [v for p in screen for v in p]
        return c.create_line(flat, fill=color, width=sw, smooth=smooth,
                             splinesteps=24, capstyle="round",
                             joinstyle="round", tags=tags)

    def _draw_shape(self, obj, final=True):
        c = self.canvas
        tags = "obj" if final else "preview"
        kind = obj["kind"]
        color = obj.get("color", FG)
        width = max(1.0, obj.get("width", 3) * self.cam_k)

        if kind == "stroke":
            return self._draw_stroke(obj["points"], color, obj.get("width", 3), tags=tags)

        if kind == "ellipse":
            # окружность/эллипс: в мировых координатах центр и радиусы
            ecx, ecy, erx, ery = ellipse_params(obj)
            sx, sy = self.w2s((ecx, ecy))
            rsx, rsy = erx * self.cam_k, ery * self.cam_k
            return c.create_oval(sx - rsx, sy - rsy, sx + rsx, sy + rsy,
                                 outline=color, width=width, tags=tags)

        # мировые координаты -> экранные
        p1 = self.w2s(obj["p1"])
        p2 = self.w2s(obj["p2"])

        if kind in ("segment", "arrow"):
            return c.create_line(p1[0], p1[1], p2[0], p2[1], fill=color,
                                 width=width, capstyle="round", tags=tags,
                                 arrow=tk.LAST if kind == "arrow" else tk.NONE,
                                 arrowshape=self._arrowshape())
        if kind == "line":
            w = max(c.winfo_width(), 2)
            h = max(c.winfo_height(), 2)
            clipped = clip_infinite(p1, p2, w, h)
            if not clipped:
                return None
            a, b = clipped
            return c.create_line(a[0], a[1], b[0], b[1], fill=color,
                                 width=width, capstyle="round", tags=tags)
        if kind == "rect":
            x1, y1 = p1
            x2, y2 = p2
            return c.create_rectangle(min(x1, x2), min(y1, y2), max(x1, x2),
                                      max(y1, y2), outline=color, width=width, tags=tags)
        if kind == "triangle":
            x1, y1 = p1
            x2, y2 = p2
            pts = ((x1 + x2) / 2.0, y1, x1, y2, x2, y2)
            return c.create_polygon(pts, outline=color, fill="", width=width, tags=tags)
        return None

    def _draw_vertex(self, obj, final=True):
        c = self.canvas
        tags = "obj" if final else "preview"
        k = self.cam_k
        x, y = self.w2s((obj["x"], obj["y"]))
        r = obj.get("r", VERTEX_R) * k
        fs = max(7, min(30, int(round(10 * k))))
        c.create_oval(x - r, y - r, x + r, y + r, fill="#23262e",
                      outline="#dfe3ea", width=2, tags=tags)
        c.create_text(x, y, text=obj.get("label", "?"), fill="#ffffff",
                      font=("Segoe UI", fs, "bold"), tags=tags)

    def _draw_edge(self, obj, final=True):
        c = self.canvas
        tags = "obj" if final else "preview"
        va = self.by_id(obj.get("a"))
        vb = self.by_id(obj.get("b"))
        if not va or not vb:
            return None
        k = self.cam_k
        x1, y1 = self.w2s((va["x"], va["y"]))
        x2, y2 = self.w2s((vb["x"], vb["y"]))
        length = math.hypot(x2 - x1, y2 - y1)
        if length < 1e-6:
            return None
        ux, uy = (x2 - x1) / length, (y2 - y1) / length
        ra = (va.get("r", VERTEX_R) + 1) * k
        rb = (vb.get("r", VERTEX_R) + 1) * k
        a = (x1 + ux * ra, y1 + uy * ra)
        b = (x2 - ux * rb, y2 - uy * rb)
        return c.create_line(a[0], a[1], b[0], b[1],
                             fill=obj.get("color", FG),
                             width=max(1.0, obj.get("width", 2) * k),
                             capstyle="round", tags=tags,
                             arrow=tk.LAST if obj.get("arrow") else tk.NONE,
                             arrowshape=self._arrowshape())

    # --------------------------------------------- привязка (snap) ---
    def snap_point(self, x, y, threshold=None):
        """Ближайшая точка привязки (пересечение/вершина/конец) или None.

        x, y — мировые координаты; порог по умолчанию — 13 экранных пикселей.
        """
        if threshold is None:
            threshold = SNAP_DIST / self.cam_k
        best = None
        bd = threshold
        for (sx, sy) in self.snap_pts:
            d = math.hypot(sx - x, sy - y)
            if d < bd:
                bd = d
                best = (sx, sy)
        return best

    def _show_snap(self, pt):
        self.canvas.delete("snap")
        if pt is not None:
            x, y = self.w2s(pt)
            self.canvas.create_oval(x - 9, y - 9, x + 9, y + 9,
                                    outline=SNAP_COLOR, width=2, tags="snap")

    # ------------------------------------------- активная фигура ---
    def _active_obj(self):
        if self.active_id is None:
            return None
        return self.by_id(self.active_id)

    def _shape_key_points(self, obj):
        """Характерные точки фигуры (концы, углы, центр) — для рамки и привязки."""
        kind = obj.get("kind")
        if kind == "image":
            cx, cy = obj["cx"], obj["cy"]
            hw, hh = obj["w"] / 2.0, obj["h"] / 2.0
            return [(cx - hw, cy - hh), (cx + hw, cy - hh),
                    (cx + hw, cy + hh), (cx - hw, cy + hh)]
        if kind not in ("segment", "arrow", "line", "ellipse", "triangle", "rect"):
            return []
        if kind in ("segment", "arrow", "line"):
            return [tuple(obj["p1"]), tuple(obj["p2"])]
        if kind == "ellipse":
            cx, cy, rx, ry = ellipse_params(obj)
            return [(cx, cy), (cx - rx, cy), (cx + rx, cy), (cx, cy - ry), (cx, cy + ry)]
        x1, y1 = obj["p1"]
        x2, y2 = obj["p2"]
        if kind == "rect":
            return [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]
        if kind == "triangle":
            return [((x1 + x2) / 2.0, y1), (x1, y2), (x2, y2)]
        return []

    def _shape_hit(self, obj, wx, wy, tol):
        """Попадание мировой точки в контур фигуры с допуском tol (мировые ед.)."""
        p = (wx, wy)
        kind = obj.get("kind")
        if kind in ("segment", "arrow"):
            return dist_point_segment(p, obj["p1"], obj["p2"]) <= tol
        if kind == "line":
            x1, y1 = obj["p1"]
            x2, y2 = obj["p2"]
            dx, dy = x2 - x1, y2 - y1
            length = math.hypot(dx, dy)
            if length < 1e-9:
                return False
            return abs((wx - x1) * dy - (wy - y1) * dx) / length <= tol
        if kind == "rect":
            x1, y1 = obj["p1"]
            x2, y2 = obj["p2"]
            cs = [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]
            return min(dist_point_segment(p, cs[i], cs[(i + 1) % 4])
                       for i in range(4)) <= tol
        if kind == "triangle":
            x1, y1 = obj["p1"]
            x2, y2 = obj["p2"]
            pts = [((x1 + x2) / 2.0, y1), (x1, y2), (x2, y2)]
            return min(dist_point_segment(p, pts[i], pts[(i + 1) % 3])
                       for i in range(3)) <= tol
        if kind == "ellipse":
            cx, cy, rx, ry = ellipse_params(obj)
            rx = max(rx, 1e-6)
            ry = max(ry, 1e-6)
            kk = math.sqrt(((wx - cx) / rx) ** 2 + ((wy - cy) / ry) ** 2)
            return abs(kk - 1.0) * min(rx, ry) <= tol
        if kind == "image":
            # картинка — сплошная область: тянем/стираем, попав в её прямоугольник
            return (abs(wx - obj["cx"]) <= obj["w"] / 2.0 + tol and
                    abs(wy - obj["cy"]) <= obj["h"] / 2.0 + tol)
        return False

    def _hit_resize_handle(self, ex, ey):
        """Попадание в правый нижний уголок рамки активной картинки."""
        obj = self._active_obj()
        if obj is None or obj.get("kind") != "image":
            return None
        sx, sy = self.w2s((obj["cx"], obj["cy"]))
        k = self.cam_k
        hx = sx + obj["w"] / 2.0 * k + 8.0
        hy = sy + obj["h"] / 2.0 * k + 8.0
        if math.hypot(ex - hx, ey - hy) <= 14.0:
            return obj
        return None

    def _geom_snapshot(self, obj):
        """Снимок геометрии активного объекта для перетаскивания/масштаба."""
        if obj["kind"] == "image":
            return {"cx": obj["cx"], "cy": obj["cy"], "w": obj["w"], "h": obj["h"]}
        if obj["kind"] == "ellipse" and "cx" in obj:
            return {"cx": obj["cx"], "cy": obj["cy"], "r": obj["r"]}
        return {"p1": list(obj["p1"]), "p2": list(obj["p2"])}

    def _apply_geom_offset(self, obj, geom, dx, dy):
        if "cx" in geom:
            obj["cx"] = geom["cx"] + dx
            obj["cy"] = geom["cy"] + dy
            if "r" in geom:
                obj["r"] = geom["r"]
            if "w" in geom:
                obj["w"] = geom["w"]
                obj["h"] = geom["h"]
        else:
            obj["p1"] = [geom["p1"][0] + dx, geom["p1"][1] + dy]
            obj["p2"] = [geom["p2"][0] + dx, geom["p2"][1] + dy]

    def _hit_active(self, ex, ey):
        """Попала ли экранная точка (клик мышью) в активную фигуру."""
        obj = self._active_obj()
        if obj is None:
            return None
        wx, wy = self.s2w(ex, ey)
        if obj.get("kind") == "image":
            tol = 0.0
        else:
            tol = obj.get("width", 3) / 2.0 + 10.0 / self.cam_k
        if self._shape_hit(obj, wx, wy, tol):
            return obj
        return None

    def bake_active(self):
        """Закрепить активную фигуру: снять рамку и пересчитать пересечения."""
        if self.active_id is None:
            return False
        obj = self._active_obj()
        self.active_id = None
        self._move = None
        self._show_snap(None)
        if obj is None:
            return False
        self.redraw()
        if obj.get("kind") == "image":
            self.status("Картинка закреплена и убрана на нижний слой")
        else:
            self.status("Фигура закреплена · пересечений: %d" % len(self.intersections))
        return True

    def _confirm_active(self):
        if self.active_id is not None:
            self.bake_active()

    def _push_move_undo(self, m):
        """Первое реальное изменение при перетаскивании — один шаг отмены."""
        if m["pushed"]:
            return
        self.undo_stack.append(m["snap0"])
        if len(self.undo_stack) > 150:
            self.undo_stack.pop(0)
        self.redo_stack.clear()
        self.dirty = True
        m["pushed"] = True

    def _move_active(self, event):
        """Перетаскивание активной фигуры с магнитной привязкой к чужим точкам."""
        m = self._move
        obj = self._active_obj()
        if m is None or obj is None:
            self._move = None
            return
        cur = self.s2w(event.x, event.y)
        dx = cur[0] - m["start"][0]
        dy = cur[1] - m["start"][1]
        snap_target = None
        if obj.get("kind") == "image":
            # картинку двигаем свободно, без привязки к точкам
            pass
        elif self._shift(event):
            # Shift — строго по горизонтали или вертикали
            if abs(dx) >= abs(dy):
                dy = 0.0
            else:
                dx = 0.0
        elif self.snap_pts:
            bd = SNAP_DIST / self.cam_k
            best = None
            for kp in m["key"]:
                cand = (kp[0] + dx, kp[1] + dy)
                for (tx, ty) in self.snap_pts:
                    d = math.hypot(tx - cand[0], ty - cand[1])
                    if d < bd:
                        bd = d
                        best = (dx + (tx - cand[0]), dy + (ty - cand[1]), (tx, ty))
            if best is not None:
                dx, dy, snap_target = best
        if not m["moved"] and abs(dx) < 1e-9 and abs(dy) < 1e-9:
            return
        self._push_move_undo(m)
        m["moved"] = True
        self._apply_geom_offset(obj, m["geom"], dx, dy)
        self.redraw()
        self._show_snap(snap_target)

    def _resize_active(self, event):
        """Масштабирование активной картинки за правый нижний уголок (пропорции)."""
        m = self._move
        obj = self._active_obj()
        if m is None or obj is None:
            self._move = None
            return
        cur = self.s2w(event.x, event.y)
        dx = cur[0] - m["start"][0]
        dy = cur[1] - m["start"][1]
        g = m["geom"]
        w0, h0 = g["w"], g["h"]
        # левый верхний угол неподвижен, правый нижний следует за курсором
        ax = g["cx"] - w0 / 2.0
        ay = g["cy"] - h0 / 2.0
        s = max((w0 + dx) / w0, (h0 + dy) / h0)
        s = max(s, (24.0 / self.cam_k) / w0)     # не меньше 24 экранных px
        nw, nh = w0 * s, h0 * s
        if not m["moved"] and abs(nw - w0) < 1e-9 and abs(nh - h0) < 1e-9:
            return
        self._push_move_undo(m)
        m["moved"] = True
        obj["w"], obj["h"] = nw, nh
        obj["cx"] = ax + nw / 2.0
        obj["cy"] = ay + nh / 2.0
        self.redraw()
        self.status("Масштаб картинки: %d%%" % int(round(s * 100)))

    # --------------------------------------------- вставка из буфера ---
    def paste_from_clipboard(self):
        """Вставить картинку или скриншот из буфера обмена (Ctrl+V / кнопка)."""
        if not PIL_OK:
            self.status("Pillow не установлен: pip install Pillow")
            return
        try:
            clip = ImageGrab.grabclipboard()
        except Exception as exc:
            self.status("Буфер обмена недоступен: %s" % exc)
            return
        img = None
        if isinstance(clip, Image.Image):
            img = clip
        elif isinstance(clip, (list, tuple)):
            # в буфере список файлов — берём первый файл-картинку
            for path in clip:
                try:
                    if isinstance(path, str) and os.path.isfile(path):
                        img = Image.open(path)
                        img.load()
                        break
                except Exception:
                    img = None
        if img is None:
            self.status("В буфере обмена нет изображения")
            return
        try:
            if img.mode not in ("RGB", "RGBA"):
                img = img.convert("RGBA")
            buf = io.BytesIO()
            img.save(buf, format="PNG")
            data = base64.b64encode(buf.getvalue()).decode("ascii")
            iw, ih = img.size
        except Exception as exc:
            self.status("Не удалось прочитать картинку: %s" % exc)
            return
        if iw < 1 or ih < 1:
            self.status("Пустое изображение")
            return

        if self.view == "plot":
            self.show_view("board")
        if self.active_id is not None:
            self.bake_active()

        c = self.canvas
        cw, ch = max(c.winfo_width(), 2), max(c.winfo_height(), 2)
        k = self.cam_k
        # вписываем в 60% холста; маленькие картинки вставляем 1:1
        f = min(1.0, cw * 0.6 / iw, ch * 0.65 / ih)
        ww, wh = iw * f / k, ih * f / k
        cx, cy = self.cam_x, self.cam_y      # центр текущего вида
        self.push_undo()
        new_id = self._new_id()
        self.objects.append({"id": new_id, "kind": "image", "cx": cx, "cy": cy,
                             "w": ww, "h": wh, "data": data})
        self.active_id = new_id
        self._move = None
        self.redraw()
        self.status("Картинка вставлена (%d×%d): тяните мышкой · уголок справа-снизу — масштаб · "
                    "Enter/Esc или клик мимо — закрепить" % (iw, ih))

    # ---------------------------------------------------------- мышь ---
    def _shift(self, event):
        return bool(event.state & 0x0001)

    def on_press(self, event):
        # клик по холсту снимает фокус с полей ввода — тогда работают Ctrl+V и горячие клавиши
        try:
            self.root.focus_set()
        except Exception:
            pass
        if self.view == "plot":
            self._plot_start_drag("left", event)
            return
        wpt = self.s2w(event.x, event.y)
        tool = self.tool

        # --- активная фигура: тянем мышкой либо закрепляем и рисуем дальше
        if self.active_id is not None:
            obj = self._hit_resize_handle(event.x, event.y)
            if obj is not None:
                # тянем за уголок картинки — масштабирование
                self._move = {"mode": "resize", "id": obj["id"], "start": wpt,
                              "geom": self._geom_snapshot(obj), "key": [],
                              "pushed": False, "moved": False,
                              "snap0": self.snapshot()}
                self._p1 = self._p2 = None
                self.canvas.delete("snap")
                self.canvas.configure(cursor="size_nw_se")
                return
            obj = self._hit_active(event.x, event.y)
            if obj is not None:
                self._move = {"mode": "move", "id": obj["id"], "start": wpt,
                              "geom": self._geom_snapshot(obj),
                              "key": self._shape_key_points(obj),
                              "pushed": False, "moved": False,
                              "snap0": self.snapshot()}
                self._p1 = self._p2 = None
                self.canvas.delete("snap")
                self.canvas.configure(cursor="fleur")
                return
            # клик мимо активной фигуры — фиксируем её
            self.bake_active()
            wpt = self.s2w(event.x, event.y)
            self._show_snap(None)

        self._p1 = wpt
        self._p2 = wpt

        if tool == "marker":
            self._stroke = [list(wpt)]
            # превью — всегда линия (у овала нельзя обновлять координаты по мере рисования)
            swift = max(1.0, self.width * self.cam_k)
            self._stroke_item = self.canvas.create_line(
                event.x, event.y, event.x + 0.1, event.y + 0.1,
                fill=self.color, width=swift, capstyle="round",
                joinstyle="round", smooth=True, splinesteps=24, tags="preview")
        elif tool == "eraser":
            self._eraser_undo = False
            self._erase_at(wpt[0], wpt[1])
        elif tool == "vertex":
            self.push_undo()
            self._add_vertex(wpt[0], wpt[1])
            self.redraw()
        elif tool == "edge":
            self._edge_from = self.find_vertex(wpt[0], wpt[1])
        elif tool in SHAPE_TOOLS:
            # магнитная привязка начала фигуры
            snap = self.snap_point(wpt[0], wpt[1])
            if snap is not None:
                self._p1 = snap
            self._show_snap(snap)

    def on_motion(self, event):
        if self.view == "plot":
            if self._plot_drag and self._plot_drag.get("kind") == "left":
                self._plot_drag_move(event)
            else:
                self._plot_hover(event.x, event.y)
            return
        if self._move is not None:
            if self._move.get("mode") == "resize":
                self._resize_active(event)
            else:
                self._move_active(event)
            return
        if self._p1 is None:
            # подсказка курсором над активной фигурой / уголком картинки
            if self.active_id is not None and self._active_obj() is not None:
                if self._hit_resize_handle(event.x, event.y) is not None:
                    self.canvas.configure(cursor="size_nw_se")
                elif self._hit_active(event.x, event.y) is not None:
                    self.canvas.configure(cursor="fleur")
                else:
                    self.canvas.configure(cursor=self._tool_cursor())
            return
        tool = self.tool
        wpt = self.s2w(event.x, event.y)
        self._p2 = wpt

        if tool == "marker" and self._stroke is not None:
            if dist(self._stroke[-1], wpt) > 1.4 / self.cam_k:
                self._stroke.append([wpt[0], wpt[1]])
                screen = [self.w2s(p) for p in self._stroke]
                flat = [v for p in screen for v in p]
                self.canvas.coords(self._stroke_item, *flat)
        elif tool == "eraser":
            self._erase_at(wpt[0], wpt[1])
        elif tool == "edge" and self._edge_from:
            self.canvas.delete("preview")
            vx, vy = self.w2s((self._edge_from["x"], self._edge_from["y"]))
            self.canvas.create_line(vx, vy, event.x, event.y,
                                    fill=MUTED, width=2, dash=(4, 3), tags="preview")
        elif tool in SHAPE_TOOLS:
            self._preview_shape(event)

    def _preview_shape(self, event):
        raw = self._p2
        self.canvas.delete("preview")
        if self.tool == "ellipse":
            # окружность строится от центра (точка нажатия) по радиусу до курсора
            r = dist(self._p1, raw)
            obj = {"kind": "ellipse", "cx": self._p1[0], "cy": self._p1[1], "r": r,
                   "color": self.color, "width": self.width}
            self._draw_shape(obj, final=False)
            sx, sy = self.w2s(self._p1)
            self.canvas.create_oval(sx - 3, sy - 3, sx + 3, sy + 3, fill=SNAP_COLOR,
                                    outline="", tags="preview")
            self._show_snap(None)
            return
        p2 = raw
        snap_pt = None
        if self._shift(event):
            if self.tool in ("segment", "line", "arrow"):
                p2 = snap45(self._p1, raw)
            elif self.tool == "rect":
                p2 = square_bbox(self._p1, raw)
        else:
            snap = self.snap_point(raw[0], raw[1])
            if snap is not None:
                p2 = snap
                snap_pt = snap
        obj = {"kind": self.tool, "p1": self._p1, "p2": p2,
               "color": self.color, "width": self.width}
        self._draw_shape(obj, final=False)
        self._show_snap(snap_pt)

    def on_release(self, event):
        if self.view == "plot":
            self._plot_drag_end(event)
            return
        if self._move is not None:
            moved = self._move.get("moved")
            self._move = None
            self.canvas.delete("snap")
            self.canvas.configure(cursor=self._tool_cursor())
            act = self._active_obj()
            if act is not None and act.get("kind") == "image":
                self.status("Картинка выделена: тяните мышкой · уголок справа-снизу — масштаб · "
                            "Enter/Esc или клик мимо — закрепить")
            elif moved:
                self.status("Фигура выделена: тяните мышкой · Enter/Esc или клик мимо — закрепить")
            return
        if self._p1 is None:
            return
        tool = self.tool
        p1 = self._p1
        raw2 = self.s2w(event.x, event.y)

        if tool == "marker" and self._stroke:
            self.canvas.delete("preview")
            self._show_snap(None)
            pts = smooth_points(self._stroke, iterations=1)
            if len(pts) > 1 and dist(pts[0], pts[-1]) < 1.0 / self.cam_k and len(pts) < 6:
                pts = pts[:1]      # клик — точка
            self.push_undo()
            self.objects.append({
                "id": self._new_id(), "kind": "stroke", "points": pts,
                "color": self.color, "width": self.width})
            self.redraw()
            self._stroke = None
            self._stroke_item = None
        elif tool == "ellipse":
            # окружность от центра: p1 — центр (с привязкой), радиус — до курсора
            self.canvas.delete("preview")
            self._show_snap(None)
            r = dist(p1, raw2)
            if r > 4.0 / self.cam_k:
                self.push_undo()
                new_id = self._new_id()
                self.objects.append({
                    "id": new_id, "kind": "ellipse",
                    "cx": float(p1[0]), "cy": float(p1[1]), "r": float(r),
                    "color": self.color, "width": self.width})
                self.active_id = new_id
                self.redraw()
                self.status("Окружность выделена: тяните мышкой · Enter/Esc или клик мимо — закрепить")
        elif tool in SHAPE_TOOLS:
            self.canvas.delete("preview")
            self._show_snap(None)
            p2 = raw2
            if self._shift(event):
                if tool in ("segment", "line", "arrow"):
                    p2 = snap45(p1, raw2)
                elif tool == "rect":
                    p2 = square_bbox(p1, raw2)
            else:
                snap = self.snap_point(raw2[0], raw2[1])
                if snap is not None:
                    p2 = snap
            if dist(p1, p2) > 4.0 / self.cam_k:
                self.push_undo()
                new_id = self._new_id()
                self.objects.append({
                    "id": new_id, "kind": tool, "p1": list(p1), "p2": list(p2),
                    "color": self.color, "width": self.width})
                # фигура остаётся активной: её можно перетащить, пока не закреплена
                self.active_id = new_id
                self.redraw()
                self.status("Фигура выделена: тяните мышкой · Enter/Esc или клик мимо — закрепить")
        elif tool == "edge":
            self.canvas.delete("preview")
            target = self.find_vertex(raw2[0], raw2[1])
            if self._edge_from and target and target["id"] != self._edge_from["id"]:
                self.push_undo()
                self.objects.append({
                    "id": self._new_id(), "kind": "edge",
                    "a": self._edge_from["id"], "b": target["id"],
                    "color": self.color, "width": max(2, self.width - 2),
                    "arrow": self.edge_arrow})
                self.redraw()
            self._edge_from = None

        self._p1 = self._p2 = None

    # --- панорамирование: плавный сдвиг холста в реальном времени ---
    def _cancel_pan_job(self):
        if self._pan_job:
            try:
                self.root.after_cancel(self._pan_job)
            except Exception:
                pass
            self._pan_job = None

    def _pan_redraw_job(self):
        """Троттлинг полной перерисовки доски во время панорамы (~60 Гц)."""
        self._pan_job = None
        if self.view == "board" and self._pan_drag is not None:
            self.redraw_board()

    # --- средняя кнопка мыши: «рука» — плавный сдвиг холста в обоих режимах ---
    def on_mpress(self, event):
        if self.view == "plot":
            self._plot_start_drag("mid", event)
            self.canvas.configure(cursor="fleur")
            return
        try:
            self.root.focus_set()
        except Exception:
            pass
        self._cancel_pan_job()
        self._pan_drag = {"sx": event.x, "sy": event.y,
                          "cx": self.cam_x, "cy": self.cam_y,
                          "lx": event.x, "ly": event.y}
        self._p1 = self._p2 = None
        self._move = None
        self._stroke = None
        self.canvas.delete("preview")
        self.canvas.delete("snap")
        self.canvas.configure(cursor="fleur")

    def on_mmotion(self, event):
        if self.view == "plot":
            if self._plot_drag and self._plot_drag.get("kind") == "mid":
                self._plot_drag_move(event)
            return
        pd = self._pan_drag
        if pd is None:
            return
        # 1) камера — точно по формуле от точки нажатия
        self.cam_x = pd["cx"] - (event.x - pd["sx"]) / self.cam_k
        self.cam_y = pd["cy"] - (event.y - pd["sy"]) / self.cam_k
        # 2) мгновенный сдвиг всего нарисованного за курсором (без перерисовки)
        dx = event.x - pd["lx"]
        dy = event.y - pd["ly"]
        if dx or dy:
            self.canvas.move("all", dx, dy)
            pd["lx"], pd["ly"] = event.x, event.y
        # 3) сетка/оси/бесконечные прямые — полная перерисовка с троттлингом ~60 Гц
        if self._pan_job is None:
            self._pan_job = self.root.after(16, self._pan_redraw_job)

    def on_mrelease(self, event):
        if self.view == "plot":
            if self._plot_drag and self._plot_drag.get("kind") == "mid":
                self._plot_drag_end(event)
            self.canvas.configure(cursor="crosshair")
            return
        pd = self._pan_drag
        if pd is not None:
            self._cancel_pan_job()
            # финальное положение — ровно по событию отпускания
            self.cam_x = pd["cx"] - (event.x - pd["sx"]) / self.cam_k
            self.cam_y = pd["cy"] - (event.y - pd["sy"]) / self.cam_k
            self._pan_drag = None
            self.canvas.configure(cursor=self._tool_cursor())
            self.dirty = True
            self.redraw_board()

    def on_rpress(self, event):
        if self.view == "plot":
            self._plot_start_drag("right", event)

    def on_rmotion(self, event):
        if self.view == "plot" and self._plot_drag and self._plot_drag.get("kind") == "right":
            self._plot_drag_move(event)

    def on_rrelease(self, event):
        if self._plot_drag and self._plot_drag.get("kind") == "right":
            self._plot_drag_end(event)

    def on_wheel(self, event):
        """Колесо мыши (bind_all): масштаб относительно позиции курсора.

        Работает и на доске, и в графиках; если курсор не над холстом
        (например, над правой панелью) — событие игнорируется.
        """
        w = max(self.canvas.winfo_width(), 2)
        h = max(self.canvas.winfo_height(), 2)
        xr = getattr(event, "x_root", None)
        yr = getattr(event, "y_root", None)
        if xr is not None and yr is not None:
            try:
                ex = xr - self.canvas.winfo_rootx()
                ey = yr - self.canvas.winfo_rooty()
            except Exception:
                return
            if not (0 <= ex <= w and 0 <= ey <= h):
                return
        else:
            ex = float(getattr(event, "x", w / 2.0))
            ey = float(getattr(event, "y", h / 2.0))
        d = getattr(event, "delta", 0)
        if not d:
            return
        steps = d / 120.0

        if self.view == "plot":
            # точка под курсором остаётся на месте при масштабировании
            mx = self.plot_cx + (ex - w / 2.0) / self.plot_scale
            my = self.plot_cy - (ey - h / 2.0) / self.plot_scale
            self.plot_scale = max(4.0, min(900.0, self.plot_scale * (1.15 ** steps)))
            self.plot_cx = mx - (ex - w / 2.0) / self.plot_scale
            self.plot_cy = my + (ey - h / 2.0) / self.plot_scale
            self.redraw_plot()
            return

        # --- обычная доска: мировая точка под курсором остаётся на месте
        wx, wy = self.s2w(ex, ey)
        self.cam_k = max(ZOOM_MIN, min(ZOOM_MAX, self.cam_k * (1.15 ** steps)))
        self.cam_x = wx - (ex - w / 2.0) / self.cam_k
        self.cam_y = wy - (ey - h / 2.0) / self.cam_k
        self._move = None
        self._p1 = self._p2 = None
        self.dirty = True
        self.redraw_board()

    # ------------------------------------------------ графики функций ---
    def _plot_start_drag(self, kind, event):
        if self._plot_job:
            try:
                self.root.after_cancel(self._plot_job)
            except Exception:
                pass
            self._plot_job = None
        self._plot_drag = {"kind": kind, "sx": event.x, "sy": event.y,
                           "cx0": self.plot_cx, "cy0": self.plot_cy,
                           "lx": event.x, "ly": event.y}

    def _plot_drag_move(self, event):
        """Плавный сдвиг графиков: мгновенный canvas.move + редкая перерисовка."""
        d = self._plot_drag
        if not d:
            return
        self.plot_cx = d["cx0"] - (event.x - d["sx"]) / self.plot_scale
        self.plot_cy = d["cy0"] + (event.y - d["sy"]) / self.plot_scale
        dx = event.x - d["lx"]
        dy = event.y - d["ly"]
        if dx or dy:
            self.canvas.move("all", dx, dy)
            d["lx"], d["ly"] = event.x, event.y
        if self._plot_job is None:
            self._plot_job = self.root.after(33, self._plot_redraw_job)

    def _plot_drag_end(self, event=None):
        """Отпускание кнопки: фиксируем позицию и делаем полную перерисовку."""
        if self._plot_job:
            try:
                self.root.after_cancel(self._plot_job)
            except Exception:
                pass
            self._plot_job = None
        d = self._plot_drag
        if d is not None and event is not None:
            self.plot_cx = d["cx0"] - (event.x - d["sx"]) / self.plot_scale
            self.plot_cy = d["cy0"] + (event.y - d["sy"]) / self.plot_scale
        self._plot_drag = None
        if self.view == "plot":
            self.redraw_plot()

    def _plot_debounce(self):
        if self._plot_job:
            try:
                self.root.after_cancel(self._plot_job)
            except Exception:
                pass
        self._plot_job = self.root.after(20, self._plot_redraw_job)

    def _plot_redraw_job(self):
        self._plot_job = None
        if self.view == "plot":
            self.redraw_plot()

    def _plot_hover(self, ex, ey):
        w = max(self.canvas.winfo_width(), 2)
        h = max(self.canvas.winfo_height(), 2)
        best = None
        bd = 14.0
        for (x, y) in self.plot_points:
            px = w / 2.0 + (x - self.plot_cx) * self.plot_scale
            py = h / 2.0 - (y - self.plot_cy) * self.plot_scale
            d = math.hypot(px - ex, py - ey)
            if d < bd:
                bd = d
                best = (x, y)
        if best is not None:
            self.plot_info.configure(text="Точка пересечения: (%.4g; %.4g)" % best, fg=FG)
        else:
            self._plot_info_default()

    def redraw_plot(self):
        self._grid_job = None
        c = self.canvas
        c.delete("all")
        c.configure(bg=PLOT_BG)
        w = max(c.winfo_width(), 2)
        h = max(c.winfo_height(), 2)
        scale = self.plot_scale
        cxw, cyh = w / 2.0, h / 2.0
        x_min = self.plot_cx - cxw / scale
        x_max = self.plot_cx + cxw / scale
        y_min = self.plot_cy - cyh / scale
        y_max = self.plot_cy + cyh / scale

        def sx(x):
            return cxw + (x - self.plot_cx) * scale

        def sy(y):
            return cyh - (y - self.plot_cy) * scale

        # --- сетка
        step = nice_step(72.0 / scale)
        minor = step / 5.0 if step / 5.0 * scale >= 9.0 else None
        if minor:
            k0 = int(math.floor(x_min / minor))
            k1 = int(math.ceil(x_max / minor))
            for k in range(k0, k1 + 1):
                v = k * minor
                if abs(v / step - round(v / step)) < 1e-6:
                    continue
                px = sx(v)
                c.create_line(px, 0, px, h, fill="#151a22", tags="pgrid")
            k0 = int(math.floor(y_min / minor))
            k1 = int(math.ceil(y_max / minor))
            for k in range(k0, k1 + 1):
                v = k * minor
                if abs(v / step - round(v / step)) < 1e-6:
                    continue
                py = sy(v)
                c.create_line(0, py, w, py, fill="#151a22", tags="pgrid")
        k0 = int(math.floor(x_min / step))
        k1 = int(math.ceil(x_max / step))
        for k in range(k0, k1 + 1):
            px = sx(k * step)
            c.create_line(px, 0, px, h, fill="#202838", tags="pgrid")
        k0 = int(math.floor(y_min / step))
        k1 = int(math.ceil(y_max / step))
        for k in range(k0, k1 + 1):
            py = sy(k * step)
            c.create_line(0, py, w, py, fill="#202838", tags="pgrid")

        # --- оси и подписи
        x_axis = y_min <= 0 <= y_max
        y_axis = x_min <= 0 <= x_max
        ox, oy = sx(0.0), sy(0.0)
        if x_axis:
            c.create_line(0, oy, w - 2, oy, fill="#8b93a1", width=2, tags="axis")
            c.create_text(w - 20, oy - 13, text="x", fill="#aab1c0",
                          font=("Segoe UI", 10, "italic"), tags="axis")
        if y_axis:
            c.create_line(ox, h, ox, 2, fill="#8b93a1", width=2, tags="axis")
            c.create_text(ox + 12, 12, text="y", fill="#aab1c0",
                          font=("Segoe UI", 10, "italic"), tags="axis")
        if x_axis:
            k0 = int(math.floor(x_min / step))
            k1 = int(math.ceil(x_max / step))
            for k in range(k0, k1 + 1):
                if k == 0:
                    continue
                px = sx(k * step)
                c.create_line(px, oy - 4, px, oy + 4, fill="#8b93a1", tags="axis")
                c.create_text(px, oy + 14, text=fmt_num(k * step), fill="#8b93a1",
                              font=("Segoe UI", 8), tags="axis")
        if y_axis:
            k0 = int(math.floor(y_min / step))
            k1 = int(math.ceil(y_max / step))
            for k in range(k0, k1 + 1):
                if k == 0:
                    continue
                py = sy(k * step)
                c.create_line(ox - 4, py, ox + 4, py, fill="#8b93a1", tags="axis")
                c.create_text(ox - 8, py, text=fmt_num(k * step), fill="#8b93a1",
                              font=("Segoe UI", 8), anchor="e", tags="axis")
        if x_axis and y_axis:
            c.create_text(ox - 9, oy + 11, text="0", fill="#8b93a1",
                          font=("Segoe UI", 8), tags="axis")

        # --- графики
        self.plot_errors = []
        self.plot_points = []
        # во время перетаскивания/анимации/движения ползунка считаем кривые реже —
        # кадры успевают за курсором и параметром a
        fast = (self._plot_drag is not None or self._anim_job is not None
                or time.monotonic() < self._param_fast_until)
        if fast:
            n = max(80, min(450, int(w / 4)))
        else:
            n = max(160, min(1400, int(w / 2)))
        xs = [x_min + (x_max - x_min) * i / n for i in range(n + 1)]
        evaluated = []
        implicit_curves = []
        for f in self.funcs:
            expr = (f.get("expr") or "").strip()
            if not expr:
                continue
            color = f.get("color", FUNC_PALETTE[0])
            kind, code, _uses_a, _err = parse_plot_formula(expr)
            if code is None:
                self.plot_errors.append("%s — ошибка записи" % expr)
                continue
            if kind == "explicit":
                ns = dict(FUNCS)
                ns["x"] = 0.0
                ns["a"] = self.param_a
                ys = []
                bad = None
                for x in xs:
                    ns["x"] = x
                    try:
                        y = float(eval(code, FUNC_GLOBALS, ns))
                        if not math.isfinite(y):
                            y = float("nan")
                    except Exception as exc:
                        y = float("nan")
                        if bad is None:
                            bad = type(exc).__name__
                    ys.append(y)
                if bad is not None and all(math.isnan(v) for v in ys):
                    self.plot_errors.append("%s — не вычисляется (%s)" % (expr, bad))
                    continue
                evaluated.append((f, code, ns, ys))
                self._draw_plot_curve(color, xs, ys, sx, sy, h)
            else:
                # неявное уравнение F(x, y) = 0: Marching Squares по видимой сетке
                ns = dict(FUNCS)
                ns["x"] = 0.0
                ns["y"] = 0.0
                ns["a"] = self.param_a
                step_px = 13.0 if fast else 9.0
                nx = max(24, min(200, int(w / step_px)))
                ny = max(18, min(150, int(h / step_px)))
                segs, valid = marching_squares_segments(
                    code, ns, x_min, x_max, y_min, y_max, nx, ny)
                if valid == 0:
                    self.plot_errors.append("%s — не вычисляется" % expr)
                    continue
                implicit_curves.append({"segments": segs, "code": code, "ns": ns,
                                        "expr": expr, "color": color})
                for (p, q) in segs:
                    c.create_line(sx(p[0]), sy(p[1]), sx(q[0]), sy(q[1]),
                                  fill=color, width=2.4, capstyle="round",
                                  joinstyle="round", tags="plot")

        # --- точки пересечения графиков и осей
        if self.plot_show_ix:
            if evaluated:
                self.plot_points = self._compute_plot_points(
                    evaluated, xs, x_min, x_max, y_min, y_max, scale)
            if implicit_curves:
                ipts = self._compute_implicit_plot_points(
                    implicit_curves, evaluated, xs, x_min, x_max, y_min, y_max, scale, h)
                self.plot_points = self._merge_plot_points(
                    self.plot_points + ipts, x_min, x_max, y_min, y_max, scale)
            for (px_, py_) in self.plot_points:
                X, Y = sx(px_), sy(py_)
                c.create_oval(X - 7, Y - 7, X + 7, Y + 7, outline=SNAP_COLOR,
                              width=1.3, tags="plot")
                c.create_oval(X - 4.5, Y - 4.5, X + 4.5, Y + 4.5, fill=IX_COLOR,
                              outline="#15181e", width=1.2, tags="plot")

        if self.plot_errors:
            self.status("Графики: есть ошибки в формулах")
        else:
            self.status("Графики: масштаб %.1f px/ед." % scale)
        self._plot_info_default()

    def _draw_plot_curve(self, color, xs, ys, sx, sy, h):
        c = self.canvas
        lim = 6.0 * h
        runs = []
        cur = []
        for x, y in zip(xs, ys):
            if y != y:                # nan — функция не определена
                if cur:
                    runs.append(cur)
                    cur = []
                continue
            py = sy(y)
            if not math.isfinite(py):
                if cur:
                    runs.append(cur)
                    cur = []
                continue
            # разрыв на асимптоте — резкий скачок вниз/вверх
            if cur and abs(py - cur[-1][1]) > 5.0 * h:
                runs.append(cur)
                cur = []
            cur.append((sx(x), max(-lim, min(lim, py))))
        if cur:
            runs.append(cur)
        for run in runs:
            if len(run) == 1:
                x0, y0 = run[0]
                c.create_oval(x0 - 1.3, y0 - 1.3, x0 + 1.3, y0 + 1.3, fill=color,
                              outline=color, tags="plot")
            else:
                flat = [v for p in run for v in p]
                c.create_line(flat, fill=color, width=2.4, capstyle="round",
                              joinstyle="round", tags="plot")

    def _merge_plot_points(self, pts, x_min, x_max, y_min, y_max, scale):
        """Фильтр по видимой области и удаление дубликатов (по экранному расстоянию)."""
        out = []
        eps = 1e-9
        for (x, y) in pts:
            if not (math.isfinite(x) and math.isfinite(y)):
                continue
            if not (x_min - eps <= x <= x_max + eps and y_min - eps <= y <= y_max + eps):
                continue
            dup = False
            for (ux, uy) in out:
                if abs(x - ux) * scale < 6.0 and abs(y - uy) * scale < 6.0:
                    dup = True
                    break
            if not dup:
                out.append((x, y))
        return out

    def _compute_implicit_plot_points(self, implicit_curves, evaluated, xs,
                                      x_min, x_max, y_min, y_max, scale, h):
        """Жёлтые точки для неявных кривых: с осями, явными и другими неявными."""
        pts = []

        # 1) пересечения неявных кривых с осями координат
        for cur in implicit_curves:
            F = cur["code"]
            nsF = cur["ns"]

            def axis_x(x, F=F, nsF=nsF):
                nsF["x"] = x
                nsF["y"] = 0.0
                try:
                    v = float(eval(F, FUNC_GLOBALS, nsF))
                except Exception:
                    return None
                return v if math.isfinite(v) else None

            if y_min <= 0.0 <= y_max:
                gs = [axis_x(x) for x in xs]
                pair_pts = []
                zeros = 0
                for k in range(len(xs) - 1):
                    g1, g2 = gs[k], gs[k + 1]
                    if g1 is None or g2 is None:
                        continue
                    if g1 == 0.0:
                        zeros += 1
                        pair_pts.append((xs[k], 0.0))
                    elif (g1 > 0) != (g2 > 0):
                        r = _bisect_root(axis_x, xs[k], xs[k + 1], g1, g2)
                        if r is not None:
                            pair_pts.append((r, 0.0))
                if zeros <= 2:       # кривая не совпадает с осью X
                    pts.extend(pair_pts)

            def axis_y(y, F=F, nsF=nsF):
                nsF["x"] = 0.0
                nsF["y"] = y
                try:
                    v = float(eval(F, FUNC_GLOBALS, nsF))
                except Exception:
                    return None
                return v if math.isfinite(v) else None

            if x_min <= 0.0 <= x_max:
                ny = max(160, min(600, int(h / 2)))
                ysv = [y_min + (y_max - y_min) * i / ny for i in range(ny + 1)]
                gs = [axis_y(y) for y in ysv]
                pair_pts = []
                zeros = 0
                for k in range(len(ysv) - 1):
                    g1, g2 = gs[k], gs[k + 1]
                    if g1 is None or g2 is None:
                        continue
                    if g1 == 0.0:
                        zeros += 1
                        pair_pts.append((0.0, ysv[k]))
                    elif (g1 > 0) != (g2 > 0):
                        r = _bisect_root(axis_y, ysv[k], ysv[k + 1], g1, g2)
                        if r is not None:
                            pair_pts.append((0.0, r))
                if zeros <= 2:       # кривая не совпадает с осью Y
                    pts.extend(pair_pts)

        # 2) пересечения неявных кривых с явными функциями y = f(x):
        # ищем смену знака F(x, f(x)) вдоль выборки x и уточняем бисекцией
        for cur in implicit_curves:
            F = cur["code"]
            nsF = cur["ns"]
            for (_f, code_e, ns_e, ys) in evaluated:
                gs = []
                for x, y in zip(xs, ys):
                    if y != y:
                        gs.append(None)
                        continue
                    nsF["x"] = x
                    nsF["y"] = y
                    try:
                        v = float(eval(F, FUNC_GLOBALS, nsF))
                    except Exception:
                        v = None
                    if v is None or not math.isfinite(v):
                        gs.append(None)
                    else:
                        gs.append(v)

                def diff(xx, F=F, nsF=nsF, code_e=code_e, ns_e=ns_e):
                    ns_e["x"] = xx
                    try:
                        yy = float(eval(code_e, FUNC_GLOBALS, ns_e))
                    except Exception:
                        return None
                    if not math.isfinite(yy):
                        return None
                    nsF["x"] = xx
                    nsF["y"] = yy
                    try:
                        vv = float(eval(F, FUNC_GLOBALS, nsF))
                    except Exception:
                        return None
                    return vv if math.isfinite(vv) else None

                pair_pts = []
                zeros = 0
                for k in range(len(xs) - 1):
                    g1, g2 = gs[k], gs[k + 1]
                    if g1 is None or g2 is None:
                        continue
                    y1, y2 = ys[k], ys[k + 1]
                    if y1 != y1 or y2 != y2:
                        continue
                    if abs(y2 - y1) * scale > 5.0 * h:   # скачок на асимптоте
                        continue
                    if g1 == 0.0:
                        zeros += 1
                        pair_pts.append((xs[k], y1))
                    elif (g1 > 0) != (g2 > 0):
                        r = _bisect_root(diff, xs[k], xs[k + 1], g1, g2)
                        if r is None:
                            continue
                        ns_e["x"] = r
                        try:
                            yr = float(eval(code_e, FUNC_GLOBALS, ns_e))
                        except Exception:
                            continue
                        if math.isfinite(yr):
                            pair_pts.append((r, yr))
                if zeros <= 2:       # совпадающие графики не засыпаем точками
                    pts.extend(pair_pts)

        # 3) пересечения неявных кривых между собой (по отрезкам Marching Squares)
        bounds = (x_min, x_max, y_min, y_max)
        for i in range(len(implicit_curves)):
            for j in range(i + 1, len(implicit_curves)):
                pts.extend(_segments_intersections(
                    implicit_curves[i]["segments"],
                    implicit_curves[j]["segments"], bounds))

        return pts

    def _compute_plot_points(self, evaluated, xs, x_min, x_max, y_min, y_max, scale):
        """Пересечения графиков с осями (f(x)=0, x=0) и между собой (f_i = f_j)."""
        pts = []
        # 1) нули функции и пересечение с осью Y
        for (f, code, ns, ys) in evaluated:
            def fn(x, ns=ns, code=code):
                ns["x"] = x
                try:
                    v = float(eval(code, FUNC_GLOBALS, ns))
                except Exception:
                    return None
                return v if math.isfinite(v) else None

            for i in range(len(xs) - 1):
                y1, y2 = ys[i], ys[i + 1]
                if y1 != y1 or y2 != y2:
                    continue
                if y1 == 0.0:
                    pts.append((xs[i], 0.0))
                elif y1 * y2 < 0:
                    r = _bisect_root(fn, xs[i], xs[i + 1], y1, y2)
                    if r is not None:
                        pts.append((r, 0.0))
            y0 = fn(0.0)
            if y0 is not None:
                pts.append((0.0, y0))

        # 2) пересечения графиков между собой
        for i in range(len(evaluated)):
            for j in range(i + 1, len(evaluated)):
                ca, na, ya = evaluated[i][1], evaluated[i][2], evaluated[i][3]
                cb, nb, yb = evaluated[j][1], evaluated[j][2], evaluated[j][3]

                def diff(x, ca=ca, na=na, cb=cb, nb=nb):
                    na["x"] = x
                    nb["x"] = x
                    try:
                        va = float(eval(ca, FUNC_GLOBALS, na))
                        vb = float(eval(cb, FUNC_GLOBALS, nb))
                    except Exception:
                        return None
                    if not (math.isfinite(va) and math.isfinite(vb)):
                        return None
                    return va - vb

                pair_pts = []
                zeros = 0
                for k in range(len(xs) - 1):
                    a1, a2 = ya[k], ya[k + 1]
                    b1, b2 = yb[k], yb[k + 1]
                    if a1 != a1 or a2 != a2 or b1 != b1 or b2 != b2:
                        continue
                    g1, g2 = a1 - b1, a2 - b2
                    if g1 == 0.0:
                        zeros += 1
                        r = xs[k]
                    elif g1 * g2 < 0:
                        r = _bisect_root(diff, xs[k], xs[k + 1], g1, g2)
                    else:
                        continue
                    if r is None:
                        continue
                    na["x"] = r
                    try:
                        yv = float(eval(ca, FUNC_GLOBALS, na))
                    except Exception:
                        yv = None
                    if yv is None or not math.isfinite(yv):
                        continue
                    pair_pts.append((r, yv))
                # совпадающие графики (f_i == f_j) — не засыпаем точками
                if zeros <= 2:
                    pts.extend(pair_pts)

        # фильтр по видимой области + удаление дубликатов
        out = []
        eps = 1e-9
        for (x, y) in pts:
            if not (x_min - eps <= x <= x_max + eps and y_min - eps <= y <= y_max + eps):
                continue
            dup = False
            for (ux, uy) in out:
                if abs(x - ux) * scale < 6.0 and abs(y - uy) * scale < 6.0:
                    dup = True
                    break
            if not dup:
                out.append((x, y))
        return out

    # ------------------------------------------------ вершины/рёбра ---
    def _new_id(self):
        self.next_id += 1
        return self.next_id - 1

    def _new_func_id(self):
        self.func_next_id = getattr(self, "func_next_id", 0) + 1
        return "f%d" % self.func_next_id

    def _next_label(self):
        if self.label_mode == "num":
            n = self.counters["num"]
            self.counters["num"] += 1
            return str(n)
        idx = self.counters["alpha"]
        self.counters["alpha"] += 1
        return alpha_label(idx)

    def _add_vertex(self, x, y):
        self.objects.append({"id": self._new_id(), "kind": "vertex",
                             "x": x, "y": y, "r": VERTEX_R,
                             "label": self._next_label()})

    def find_vertex(self, x, y):
        for obj in reversed(self.objects):
            if obj["kind"] == "vertex":
                if dist((x, y), (obj["x"], obj["y"])) <= obj.get("r", VERTEX_R) + 8.0 / self.cam_k:
                    return obj
        return None

    # --------------------------------------------------------- ластик ---
    def _erase_at(self, x, y):
        victim = self._hit_test(x, y)
        if victim is None:
            return
        if not self._eraser_undo:
            self.push_undo()
            self._eraser_undo = True
        self._remove_object(victim)
        self.redraw()

    def _remove_object(self, victim):
        if victim["kind"] == "vertex":
            self.objects = [o for o in self.objects
                            if not (o["kind"] == "edge" and victim["id"] in (o["a"], o["b"]))]
        self.objects = [o for o in self.objects if o is not victim]

    def _hit_test(self, x, y):
        """Что под мировой точкой (x, y): вершины -> рёбра -> фигуры -> штрихи.

        Допуски заданы в экранных пикселях и пересчитываются через масштаб камеры.
        """
        p = (x, y)
        k = self.cam_k
        # сверху вниз: вершины -> рёбра -> фигуры -> штрихи
        for obj in reversed(self.objects):
            if obj["kind"] == "vertex":
                if dist(p, (obj["x"], obj["y"])) <= obj.get("r", VERTEX_R) + 4.0 / k:
                    return obj
        for obj in reversed(self.objects):
            if obj["kind"] == "edge":
                va, vb = self.by_id(obj["a"]), self.by_id(obj["b"])
                if va and vb and dist_point_segment(
                        p, (va["x"], va["y"]), (vb["x"], vb["y"])) < 8.0 / k:
                    return obj
        for obj in reversed(self.objects):
            kind = obj["kind"]
            if kind == "stroke":
                if dist_point_polyline(p, obj["points"]) < obj.get("width", 3) / 2 + 6.0 / k:
                    return obj
            elif kind == "line":
                # бесконечную прямую проверяем по видимому отрезку на экране
                w = max(self.canvas.winfo_width(), 2)
                h = max(self.canvas.winfo_height(), 2)
                a = self.w2s(obj["p1"])
                b = self.w2s(obj["p2"])
                clipped = clip_infinite(a, b, w, h)
                if clipped and dist_point_segment(self.w2s(p), clipped[0], clipped[1]) < 8:
                    return obj
            elif kind in ("segment", "arrow", "rect", "triangle", "ellipse"):
                if self._shape_hit(obj, x, y, 8.0 / k):
                    return obj
        # картинки лежат на нижнем слое — стираются, только если сверху нет линий
        for obj in reversed(self.objects):
            if obj["kind"] == "image" and self._shape_hit(obj, x, y, 2.0 / k):
                return obj
        return None

    # ---------------------------------------------------- отмена/возврат ---
    def snapshot(self):
        return {"objects": json.loads(json.dumps(self.objects)),
                "counters": dict(self.counters), "next_id": self.next_id}

    def push_undo(self):
        self.undo_stack.append(self.snapshot())
        if len(self.undo_stack) > 150:
            self.undo_stack.pop(0)
        self.redo_stack.clear()
        self.dirty = True

    def _restore_state(self, state):
        self.objects = state["objects"]
        self.counters = state["counters"]
        self.next_id = state["next_id"]
        self._p1 = self._p2 = None
        self._stroke = None
        self._stroke_item = None
        self._edge_from = None
        self._move = None
        self._pan_drag = None
        self._plot_drag = None
        self._cancel_pan_job()
        # если отменённая фигура была активной — снимаем выделение
        if self.active_id is not None and self.by_id(self.active_id) is None:
            self.active_id = None
        self.refresh()

    def undo(self):
        if not self.undo_stack:
            self.status("Отменять нечего")
            return
        self.redo_stack.append(self.snapshot())
        self._restore_state(self.undo_stack.pop())
        self.dirty = True
        self.status("Отменено")

    def redo(self):
        if not self.redo_stack:
            self.status("Возвращать нечего")
            return
        self.undo_stack.append(self.snapshot())
        self._restore_state(self.redo_stack.pop())
        self.dirty = True
        self.status("Возвращено")

    def clear(self):
        if not self.objects:
            return
        self.push_undo()
        self.objects = []
        self.counters = {"num": 1, "alpha": 0}
        self.active_id = None
        self._move = None
        self.refresh()
        self.status("Холст очищен (Ctrl+Z — вернуть)")

    # ------------------------------------------------------ сохранение ---
    def save(self, silent=False):
        self._sync_funcs_from_ui()
        data = {"version": 2, "objects": self.objects,
                "grid": self.grid_mode, "label_mode": self.label_mode,
                "edge_arrow": self.edge_arrow, "counters": self.counters,
                "next_id": self.next_id,
                "funcs": [{"expr": f.get("expr", ""), "color": f.get("color", FUNC_PALETTE[0])}
                          for f in self.funcs],
                "plot": {"scale": self.plot_scale, "cx": self.plot_cx, "cy": self.plot_cy,
                         "ix": self.plot_show_ix, "a": self.param_a},
                "camera": {"x": self.cam_x, "y": self.cam_y, "k": self.cam_k},
                "view": self.view}
        try:
            tmp = self.save_path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(data, f, ensure_ascii=False)
            os.replace(tmp, self.save_path)
            self.dirty = False
            self.status("Сохранено " + time.strftime("%H:%M:%S"))
        except Exception as exc:
            self.status("Ошибка сохранения: %s" % exc)

    def load(self):
        if not os.path.exists(self.save_path):
            self.status("Новая доска")
            return
        try:
            with open(self.save_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            self.objects = data.get("objects", [])
            self._img_cache = {}
            self._photo_cache = {}
            self.grid_mode = data.get("grid", "cells")
            if self.grid_mode not in CANVAS_BG:
                self.grid_mode = "cells"
            self.label_mode = data.get("label_mode", "num")
            self.edge_arrow = bool(data.get("edge_arrow", False))
            self.counters = data.get("counters", {"num": 1, "alpha": 0})
            self.next_id = data.get("next_id", len(self.objects) + 1)
            if isinstance(data.get("funcs"), list):
                self.funcs = []
                for i, f in enumerate(data["funcs"]):
                    if not isinstance(f, dict):
                        continue
                    self.funcs.append({
                        "id": self._new_func_id(),
                        "expr": str(f.get("expr", "")),
                        "color": f.get("color", FUNC_PALETTE[i % len(FUNC_PALETTE)])})
            plot = data.get("plot") if isinstance(data.get("plot"), dict) else {}
            try:
                self.plot_scale = max(4.0, min(900.0, float(plot.get("scale", 46.0))))
                self.plot_cx = float(plot.get("cx", 0.0))
                self.plot_cy = float(plot.get("cy", 0.0))
            except Exception:
                self.plot_scale, self.plot_cx, self.plot_cy = 46.0, 0.0, 0.0
            self.plot_show_ix = bool(plot.get("ix", True))
            try:
                self.param_a = max(-10.0, min(10.0, float(plot.get("a", 1.0))))
            except Exception:
                self.param_a = 1.0
            cam = data.get("camera") if isinstance(data.get("camera"), dict) else {}
            try:
                self.cam_x = float(cam.get("x", 0.0))
                self.cam_y = float(cam.get("y", 0.0))
                self.cam_k = max(ZOOM_MIN, min(ZOOM_MAX, float(cam.get("k", 1.0))))
            except Exception:
                self.cam_x, self.cam_y, self.cam_k = 0.0, 0.0, 1.0
            self.active_id = None
            self._move = None
            self._pan_drag = None
            self._plot_drag = None
            self._cancel_pan_job()
            self.view = "plot" if data.get("view") == "plot" else "board"
            self.status("Загружено из автосохранения")
        except Exception as exc:
            self.status("Не удалось загрузить: %s" % exc)

    def autosave_tick(self):
        if self.dirty:
            self.save()
        self.root.after(20000, self.autosave_tick)

    def on_close(self):
        self.save()
        self.root.destroy()


def _bring_to_front(root):
    """Вывести окно на передний план при запуске (обход блокировки переднего плана)."""
    try:
        root.update_idletasks()
        root.lift()
        root.attributes("-topmost", True)
        root.focus_force()
        u = ctypes.windll.user32
        hwnd = u.GetParent(root.winfo_id())
        u.keybd_event(0x12, 0, 0, 0)      # Alt down — снимает блокировку
        u.SetForegroundWindow(hwnd)
        u.keybd_event(0x12, 0, 2, 0)      # Alt up
        u.BringWindowToTop(hwnd)
        root.after(700, lambda: root.attributes("-topmost", False))
    except Exception:
        pass


def main():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    root = tk.Tk()
    app = Board(root)
    _bring_to_front(root)
    root.after(20000, app.autosave_tick)
    root.mainloop()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        import traceback
        try:
            with open(ERROR_FILE, "w", encoding="utf-8") as f:
                f.write(traceback.format_exc())
        except Exception:
            pass
        try:
            import tkinter.messagebox as mb
            mb.showerror("Доска", "Ошибка запуска. Подробности: " + ERROR_FILE)
        except Exception:
            pass
        raise
