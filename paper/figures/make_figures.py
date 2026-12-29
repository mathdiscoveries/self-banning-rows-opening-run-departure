"""Generate the three figures of the paper on self-banning rows (OEIS A398589).

Standalone exact-integer script (zero imports from compute.py). Writes 300-DPI PNGs of
the sizes below. The PDFs show them smaller, the last two at 54 and 58 percent of
the text width in the illustrated edition:
  - figures/hero_departure.png (6.85in x 1.72in, aspect ratio 3.98:1)
  - figures/discovery_architecture.png (7.14in x 3.28in)
  - figures/residue_departures.png (7.14in x 3.30in)
"""

import os
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
DPI = 300
FS = 8.0
TEXTWIDTH = 7.14

plt.rcParams.update(
    {
        "font.family": ["DejaVu Sans", "Arial"],
        "font.size": FS,
        "mathtext.fontset": "dejavusans",
    }
)

INK = "#1f2328"
GREY = "#707882"
LIGHT = "#eceef1"
CLASS_COLOR = {
    "odd": "#2b5c8f",
    "even": "#c76d1d",
    "six": "#2f7d49",
    "twelve": "#b83227",
}
REPLAY = "#d7e8d0"
DEPART_FILL = "#f7d4d0"
DEPART_EDGE = "#b83227"
VALUE_COLOR = ["#3b1f5e", "#2b5c8f", "#2f7d49", "#e0a91b"]
TAG = "#e6eef7"
MOD12 = "$n\\,\\mathrm{mod}\\,12$"


def row_prefix(n, length):
    """Return a_n(0..length-1) directly from the greedy banning rule."""
    free = {}
    out = []
    for t in range(length):
        v = n
        while free.get(v, 0) > t:
            v += 1
        out.append(v)
        free[v] = t + v + 1
    return out


def row_cycle(n):
    """Exact least period L, threshold T0, and prefix up to repeat of W = (n+1)^2 terms."""
    W = (n + 1) ** 2
    free = [0] * (W + 2)
    a = []
    seen = {}
    t = 0
    while True:
        v = n
        while free[v] > t:
            v += 1
        a.append(v)
        free[v] = t + v + 1
        t += 1
        if t >= W:
            key = tuple(a[t - W : t])
            if key in seen:
                j = seen[key]
                break
            seen[key] = t
    L = t - j
    T0 = j - W
    while T0 > 0 and a[T0 - 1] == a[T0 - 1 + L]:
        T0 -= 1
    return L, T0, a


def proj_cycle(n, K):
    """Exact greedy cycle on {n, ..., n+K-1} alone."""
    free = [0] * K
    word = []
    seen = {}
    t = 0
    while True:
        state = tuple(f - t if f > t else 0 for f in free)
        if state in seen:
            j = seen[state]
            break
        seen[state] = t
        for d in range(K):
            if free[d] <= t:
                free[d] = t + n + d + 1
                word.append(n + d)
                break
        else:
            word.append(-1)
        t += 1
    L = t - j
    T0 = j
    while T0 > 0 and word[T0 - 1] == word[T0 - 1 + L]:
        T0 -= 1
    return L, T0, word


def periodic_at(L, T0, seq, i):
    if i < len(seq):
        return seq[i]
    return seq[T0 + (i - T0) % L]


def departure_proj(n, kmax=8):
    for K in range(2, kmax + 1):
        L, T0, word = proj_cycle(n, K)
        Q = -(-T0 // L) * L
        for s in range(K):
            if periodic_at(L, T0, word, Q + s) != n + s:
                return s
    raise ValueError(f"no departure found for n={n}")


def aligned_cycle(n, length):
    L, T0, a = row_cycle(n)
    Q = -(-T0 // L) * L
    return [periodic_at(L, T0, a, Q + i) for i in range(length)]


def class_of(n):
    if n == 12:
        return "twelve"
    if n % 2:
        return "odd"
    return "even" if n % 3 else "six"


def inch_axes(fig, x, y, w, h):
    W, H = fig.get_size_inches()
    ax = fig.add_axes([x / W, y / H, w / W, h / H])
    ax.set_xlim(0, w)
    ax.set_ylim(0, h)
    ax.axis("off")
    return ax


def cell(ax, x, y, w, h, text, face="white", edge=GREY, lw=0.5, color=INK, weight="normal", size=FS):
    ax.add_patch(Rectangle((x, y), w, h, facecolor=face, edgecolor=edge, linewidth=lw))
    if text != "":
        ax.text(x + w / 2, y + h / 2, str(text), ha="center", va="center", fontsize=size, color=color, weight=weight)


def hero(s0):
    """Page-1 hero banner at 3.98:1 print scale (6.85in x 1.72in)."""
    W, H = 6.85, 1.72
    fig = plt.figure(figsize=(W, H))

    # Panel A: row 3 prefix and opening run.
    ax = inch_axes(fig, 0.0, 0.0, 2.66, H)
    ax.text(0.03, 1.59, "Row $n = 3$ of OEIS A398589", weight="bold", fontsize=8.5, va="center", color=INK)
    ax.text(0.03, 1.40, "least $v \\geq n$ absent from the", va="center", color=INK)
    ax.text(0.03, 1.25, "previous $v$ terms", va="center", color=INK)
    row = row_prefix(3, 16)
    cw, ch, y0 = 0.160, 0.24, 0.68
    for i, v in enumerate(row):
        face = REPLAY if i <= 3 else "white"
        cell(ax, 0.03 + i * cw, y0, cw, ch, v, face=face)
    ax.text(0.03, y0 + ch + 0.06, "$t = 0, 1, 2, \\ldots$", fontsize=FS, color=GREY, va="bottom")
    xs, xe = 0.03, 0.03 + 4 * cw
    ax.plot([xs, xs, xe, xe], [y0 - 0.04, y0 - 0.09, y0 - 0.09, y0 - 0.04], color=INK, lw=0.6)
    ax.text((xs + xe) / 2, y0 - 0.14, "opening run", ha="center", va="top", color=INK)
    ax.text(0.03, 0.19, "threshold $T_0 = 47$, least period $L = 32$", va="center", color=INK)

    # Panel B: aligned cycle prefix vs opening run.
    ax = inch_axes(fig, 2.78, 0.0, 2.15, H)
    ax.text(0.0, 1.59, "Cycle from an aligned $Q$", weight="bold", fontsize=8.5, va="center", color=INK)
    cw, ch = 0.19, 0.195
    for r, n in enumerate((11, 10, 6, 12)):
        y = 1.22 - r * 0.250
        cyc = aligned_cycle(n, 6)
        s = s0[n]
        ax.text(0.0, y + ch / 2, f"$n = {n}$", va="center", color=INK)
        for i, v in enumerate(cyc):
            if i < s:
                cell(ax, 0.50 + i * cw, y, cw, ch, v, face=REPLAY)
            elif i == s:
                cell(ax, 0.50 + i * cw, y, cw, ch, v, face=DEPART_FILL, edge=DEPART_EDGE, lw=1.0, weight="bold")
            else:
                cell(ax, 0.50 + i * cw, y, cw, ch, v, color=GREY)
        ax.text(0.50 + 6 * cw + 0.06, y + ch / 2, f"$s_0 = {s}$", va="center", color=CLASS_COLOR[class_of(n)], weight="bold")
    ax.add_patch(Rectangle((0.0, 0.10), 0.13, 0.11, facecolor=REPLAY, edgecolor=GREY, linewidth=0.5))
    ax.text(0.17, 0.155, "matches $n + i$", va="center", color=INK)
    ax.add_patch(Rectangle((1.10, 0.10), 0.13, 0.11, facecolor=DEPART_FILL, edgecolor=DEPART_EDGE, linewidth=1.0))
    ax.text(1.27, 0.155, "first departure", va="center", color=INK)

    # Panel C: departure index s0(n) across 3 <= n <= 36.
    ax = fig.add_axes([5.30 / W, 0.34 / H, 1.48 / W, 1.10 / H])
    for n in sorted(s0):
        cls = class_of(n)
        ax.scatter(
            n,
            s0[n],
            s=18 if n != 12 else 40,
            color=CLASS_COLOR[cls],
            marker="o" if n != 12 else "*",
            zorder=3,
            linewidths=0,
        )
    ax.set_xlim(1, 38)
    ax.set_ylim(1.4, 5.7)
    ax.set_yticks([2, 3, 4, 5])
    ax.set_xticks([3, 12, 24, 36])
    ax.tick_params(labelsize=FS, length=2, pad=1.5)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.grid(axis="y", color=LIGHT, lw=0.6, zorder=0)
    ax.set_xlabel("$n$", fontsize=FS, labelpad=0)
    ax.annotate(
        "$n = 12$",
        xy=(12, 5),
        xytext=(18, 5.10),
        fontsize=FS,
        color=CLASS_COLOR["twelve"],
        va="center",
        arrowprops=dict(arrowstyle="-", color=CLASS_COLOR["twelve"], lw=0.6),
    )
    fig.text(5.02 / W, 1.59 / H, "$s_0(n)$ for $3 \\leq n \\leq 36$", weight="bold", fontsize=8.5, va="center", color=INK)
    fig.text(5.02 / W, 0.90 / H, "$s_0$", fontsize=FS, va="center", rotation=90, color=INK)

    out = os.path.join(HERE, "hero_departure.png")
    fig.savefig(out, dpi=DPI)
    plt.close(fig)
    return out


def box(ax, x, y, w, h, face="white", edge=GREY, lw=0.6):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=0.04", facecolor=face, edgecolor=edge, linewidth=lw))


def lines(ax, x, y, rows, step=0.135, **kw):
    for i, text in enumerate(rows):
        ax.text(x, y - i * step, text, va="top", **kw)


def architecture():
    """Section 1 discovery and proof architecture schematic."""
    W, H = TEXTWIDTH, 3.28
    fig = plt.figure(figsize=(W, H))
    ax = inch_axes(fig, 0.0, 0.0, W, H)
    cols = [(0.04, 2.14), (2.27, 2.20), (4.56, 2.54)]
    heads = ["1  Exact Departure Law", "2  Verification Pipeline", "3  Proof Coverage (30/30 Lean)"]
    for (x, w), head in zip(cols, heads):
        box(ax, x, 2.96, w, 0.26, face=INK, edge=INK)
        ax.text(x + 0.09, 3.09, head, color="white", weight="bold", fontsize=8.3, va="center")

    # Column 1.
    x, w = cols[0]
    box(ax, x, 0.56, w, 2.32, face="#f7f9fb")
    lines(ax, x + 0.08, 2.80, ["Departure law (Theorem 1)"], weight="bold", color=INK)
    lines(
        ax,
        x + 0.08,
        2.62,
        [
            "For every $n \\geq 3$ and every aligned",
            "periodic multiple $Q$, the cycle",
            "$a_n(Q), a_n(Q+1), \\ldots$ replays the",
            "opening run $n, n+1, \\ldots$ for",
            "exactly $s_0(n)$ terms:",
        ],
        color=INK,
    )
    rows = [
        ("$n$ odd", "2", "odd"),
        ("$n$ even, $3 \\nmid n$", "3", "even"),
        ("$6 \\mid n$, $n \\neq 12$", "4", "six"),
        ("$n = 12$", "5", "twelve"),
    ]
    for i, (label, val, cls) in enumerate(rows):
        y = 1.78 - i * 0.205
        ax.add_patch(Rectangle((x + 0.08, y - 0.075), 0.06, 0.15, facecolor=CLASS_COLOR[cls], linewidth=0))
        ax.text(x + 0.20, y, label, va="center", color=INK)
        ax.text(x + 1.50, y, f"$s_0 = {val}$", va="center", weight="bold", color=CLASS_COLOR[cls])
    lines(
        ax,
        x + 0.08,
        1.03,
        [
            "For $n \\neq 12$: $s_0(n) = \\min(m(n), 4)$,",
            "$m(n)$ least non-divisor (Cor. 2).",
        ],
        color=INK,
    )

    # Column 2.
    x, w = cols[1]
    stages = [
        ("Full rows $1 \\leq n \\leq 12$", "repeated $(n+1)^2$-term windows"),
        ("Projected sweep $3 \\leq n \\leq 36$", "greedy projections on $K$ values"),
        ("Law by " + MOD12, "unique exception $n = 12$ ($s_0 = 5$)"),
        ("Analytic & symbolic proofs", "all classes & backward $B$ chains"),
        ("Pure core Lean 4.35", "30/30 compared; zero Mathlib"),
    ]
    for i, (a, b) in enumerate(stages):
        y = 2.46 - i * 0.470
        box(ax, x, y, w, 0.40, face="#f7f9fb")
        ax.text(x + 0.09, y + 0.27, str(i + 1), weight="bold", fontsize=8.3, va="center", color=CLASS_COLOR["odd"])
        ax.text(x + 0.27, y + 0.27, a, va="center", weight="bold", color=INK)
        ax.text(x + 0.27, y + 0.11, b, va="center", color=INK)
        if i < len(stages) - 1:
            ax.annotate("", xy=(x + w / 2, y - 0.065), xytext=(x + w / 2, y), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=0.6, mutation_scale=6))

    # Column 3.
    x, w = cols[2]
    parts = [
        ("Foundations & pure cases", "opening run, $(n+1)^2$ bound, $n=1,2$"),
        ("$n$ odd", "2-clock $P_2 = m^2$; hits $n$ at $(n+1)/2$"),
        ("$n$ even, $3 \\nmid n$", "3-clock $P_3$; chains merge"),
        ("$6 \\mid n$ fourth clock", "$P_4$; 3 excluded group patterns"),
        ("$n \\equiv 6\\ (\\mathrm{mod}\\ 12)$", "chain meets $n+2$ at step $n/2+2$"),
        ("$n = 12k$, $k \\geq 6$", "corridor; 34/35 regimes via decide"),
        ("$n = 12, 24, 36, 48, 60$", "pure-kernel bitmask & forward check"),
    ]
    for i, (a, b) in enumerate(parts):
        y = 2.58 - i * 0.335
        box(ax, x, y, w, 0.30, face="white")
        ax.text(x + 0.08, y + 0.205, a, va="center", weight="bold", color=INK)
        ax.text(x + 0.08, y + 0.075, b, va="center", color=INK)
        ax.add_patch(Rectangle((x + w - 0.64, y + 0.15), 0.58, 0.12, facecolor=TAG, linewidth=0))
        ax.text(x + w - 0.35, y + 0.21, "Lean kernel", ha="center", va="center", fontsize=FS, color=INK)

    ax.plot([0.04, W - 0.04], [0.50, 0.50], color=GREY, lw=0.5)
    ax.text(
        0.04,
        0.385,
        "Scope: the Lean library proves all 30 compared statements with standard axioms (propext, Classical.choice, Quot.sound).",
        va="center",
        color=INK,
    )
    ax.text(
        0.04,
        0.235,
        "Challenge.lean states them with placeholders for the proofs; Solution.lean re-exports the library's proofs.",
        va="center",
        color=INK,
    )
    ax.text(
        0.04,
        0.085,
        "Outside those 30 statements: sharp extinction depth $n(3n+7)/4$, use counts in $P_3, P_4$, and closed forms for full $L(n)$ and $T_0(n)$.",
        va="center",
        color=INK,
    )

    out = os.path.join(HERE, "discovery_architecture.png")
    fig.savefig(out, dpi=DPI)
    plt.close(fig)
    return out


def residues(s0):
    """Section 4 figure: row 12 grid clocks, residue-class map, and row 12 alignment."""
    W, H = TEXTWIDTH, 3.30
    fig = plt.figure(figsize=(W, H))

    # Panel (a): row 12 in lines of width 13.
    n, m, nrow = 12, 13, 91
    a = row_prefix(n, m * nrow)
    ax = inch_axes(fig, 0.0, 1.88, W, 1.42)
    ax.text(
        0.04,
        1.32,
        "(a) Row $12$, terms $0$ to $1{,}182$, in lines of width $13$: line $q$ holds $a_{12}(13q), \\ldots, a_{12}(13q + 12)$",
        weight="bold",
        va="center",
        color=INK,
    )
    cw = 0.0655
    x0, y0 = 0.50, 0.22
    for t, v in enumerate(a):
        q, r = divmod(t, m)
        face = VALUE_COLOR[v - n] if v < n + 4 else LIGHT
        ax.add_patch(Rectangle((x0 + q * cw, y0 + (m - 1 - r) * cw), cw, cw, facecolor=face, linewidth=0))
    for r in (0, 6, 12):
        ax.text(x0 - 0.05, y0 + (m - 1 - r + 0.5) * cw, str(r), ha="right", va="center", color=INK)
    ax.text(0.04, y0 + m * cw / 2, "residue", rotation=90, va="center", ha="left", color=INK)
    for q in (0, 30, 60, 90):
        ax.text(x0 + (q + 0.5) * cw, y0 - 0.03, str(q), ha="center", va="top", color=INK)
    lx = x0 + nrow * cw + 0.12
    labels = ["12", "13", "14", "15", "$\\geq 16$"]
    faces = VALUE_COLOR + [LIGHT]
    for i, (lab, face) in enumerate(zip(labels, faces)):
        y = y0 + m * cw - 0.15 - i * 0.18
        ax.add_patch(Rectangle((lx, y), 0.12, 0.12, facecolor=face, edgecolor=GREY, linewidth=0.4))
        ax.text(lx + 0.17, y + 0.06, lab, va="center", color=INK)
    ax.text(x0 + nrow * cw + 0.16, y0 - 0.03, "line $q$", ha="left", va="top", color=INK)

    # Panel (b): s0(n) by n mod 12.
    ax = inch_axes(fig, 0.0, 0.0, 4.70, 1.80)
    ax.text(0.04, 1.70, "(b) Departure index $s_0(n)$ for $1 \\leq n \\leq 36$, grouped by " + MOD12, weight="bold", va="center", color=INK)
    cw, ch = 0.32, 0.34
    x0, ytop = 0.62, 1.36
    for c in range(12):
        ax.text(x0 + (c + 0.5) * cw, ytop + 0.12, str((c + 1) % 12), ha="center", va="center", color=GREY)
    ax.text(0.04, ytop + 0.12, MOD12, va="center", color=GREY)
    for b in range(3):
        y = ytop - (b + 1) * ch
        ax.text(0.04, y + ch / 2, f"{12 * b + 1} to {12 * b + 12}", va="center", color=INK)
        for c in range(12):
            n = 12 * b + c + 1
            x = x0 + c * cw
            if n < 3:
                cell(ax, x, y, cw, ch, "", face=LIGHT)
                ax.text(x + cw / 2, y + ch / 2, "pure", ha="center", va="center", color=GREY, fontsize=FS)
                continue
            cls = class_of(n)
            edge = DEPART_EDGE if n == 12 else "white"
            cell(ax, x, y, cw, ch, s0[n], face=CLASS_COLOR[cls], edge=edge, lw=1.6 if n == 12 else 0.8, color="white", weight="bold")
    ax.text(0.04, 0.10, "odd: 2   even, $3 \\nmid n$: 3   $6 \\mid n$: 4   $n = 12$: 5   (rows 1, 2 pure)", va="center", color=INK)

    # Panel (c): exceptional cycle of row 12.
    ax = inch_axes(fig, 4.64, 0.0, W - 4.64, 1.80)
    ax.text(0.0, 1.70, "(c) Row 12 replays five terms", weight="bold", va="center", color=INK)
    opening = row_prefix(12, 7)
    cyc = aligned_cycle(12, 7)
    cw, ch = 0.245, 0.26
    x0 = 0.72
    for i in range(7):
        ax.text(x0 + (i + 0.5) * cw, 1.42, str(i), ha="center", va="center", color=GREY)
    ax.text(0.0, 1.42, "$i$", va="center", color=GREY)
    ax.text(0.0, 1.13, "$a_{12}(i)$", va="center", color=INK)
    ax.text(0.0, 0.79, "$a_{12}(Q+i)$", va="center", color=INK)
    for i in range(7):
        cell(ax, x0 + i * cw, 1.00, cw, ch, opening[i])
        if i < s0[12]:
            cell(ax, x0 + i * cw, 0.66, cw, ch, cyc[i], face=REPLAY)
        elif i == s0[12]:
            cell(ax, x0 + i * cw, 0.66, cw, ch, cyc[i], face=DEPART_FILL, edge=DEPART_EDGE, lw=1.0, weight="bold")
        else:
            cell(ax, x0 + i * cw, 0.66, cw, ch, cyc[i], color=GREY)
    ax.text(0.0, 0.40, "least period $5{,}915$; aligned cycle", va="center", color=INK)
    ax.text(0.0, 0.24, "writes $18$ where opening has $17$", va="center", color=INK)

    out = os.path.join(HERE, "residue_departures.png")
    fig.savefig(out, dpi=DPI)
    plt.close(fig)
    return out


def main():
    s0 = {n: departure_proj(n) for n in range(3, 37)}
    for n in range(3, 13):
        L, T0, a = row_cycle(n)
        Q = -(-T0 // L) * L
        s = next(i for i in range(n + 1) if periodic_at(L, T0, a, Q + i) != a[i])
        assert s == s0[n], (n, s, s0[n])
    for path in (hero(s0), architecture(), residues(s0)):
        print(path)


if __name__ == "__main__":
    main()
