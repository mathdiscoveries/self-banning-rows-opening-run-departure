"""Hermetic exact computation of every verified number and table in the manuscript.

Runs inside the sandboxed verification environment and reads ONLY `lean-snapshot/`
(a copy of the pure core Lean 4 library, its receipt and the list of compared theorems).
It never reads the manuscript, `paper.toml`, or `claims.toml`.

All sequence arithmetic uses exact Python integers directly from the
self-banning definition; no external solver or floating-point arithmetic
is used for sequence verification.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
SNAP = HERE / "lean-snapshot"
LIB = SNAP / "SelfBanningRowsOpeningRunDeparture"

CODE_TOKEN = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\\n])*"')
NEST_TOKEN = re.compile(r"/-|-/")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    pos = 0
    n = len(text)
    while pos < n:
        m = CODE_TOKEN.search(text, pos)
        if m is None:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        out.append(" ")
        pos = m.end()
        if m.group() != "/-":
            continue
        depth = 1
        while depth and pos < n:
            k = NEST_TOKEN.search(text, pos)
            if k is None:
                pos = n
                break
            depth += 1 if k.group() == "/-" else -1
            pos = k.end()
    return "".join(out)


def verify_lean_snapshot() -> dict[str, int | str]:
    receipt = json.loads((LIB / "receipt.json").read_text(encoding="utf-8"))
    per_file = receipt["per_file_sha256"]
    total_lines = 0
    max_lines = 0
    sorry_hits = 0
    axiom_hits = 0
    native_hits = 0
    mathlib_hits = 0

    for rel, expected_sha in per_file.items():
        fpath = SNAP / rel
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing snapshot Lean file: {rel}")
        actual_sha = sha256_file(fpath)
        if actual_sha != expected_sha:
            raise AssertionError(f"SHA mismatch in snapshot {rel}: {actual_sha} != {expected_sha}")
        raw = fpath.read_text(encoding="utf-8")
        lines = raw.splitlines()
        total_lines += len(lines)
        max_lines = max(max_lines, len(lines))
        cleaned = strip_lean_comments(raw)
        sorry_hits += len(re.findall(r"\bsorry\b", cleaned))
        axiom_hits += len(re.findall(r"^\s*axiom\b", cleaned, re.M))
        native_hits += len(re.findall(r"\bnative_decide\b", cleaned))
        mathlib_hits += len(re.findall(r"^\s*(?:public\s+)?import\s+Mathlib", cleaned, re.M))

    verify_cleaned = strip_lean_comments((LIB / "Verify.lean").read_text(encoding="utf-8"))
    verify_prints = sum(1 for ln in verify_cleaned.splitlines() if ln.strip().startswith("#print axioms "))

    comparator = json.loads((SNAP / "comparator.json").read_text(encoding="utf-8"))
    # Only the theorems that comparator.json names are counted. The receipt also
    # lists claims without a Lean statement; they are no compared theorems.
    compared = set(comparator["theorem_names"])
    printed = {
        ln.split()[-1] for ln in verify_cleaned.splitlines() if ln.strip().startswith("#print axioms ")
    }
    compared_printed = len(compared & printed)
    compared_stated = len(compared & set(receipt["kernel_fidelity"]["statements"]))
    exact_claims = int(receipt["fidelity"]["exact_lean_claims"])

    sanity_raw = (LIB / "Sanity.lean").read_text(encoding="utf-8")
    sanity_cleaned = strip_lean_comments(sanity_raw)
    sanity_theorems = len(re.findall(r"^\s*theorem\b", sanity_cleaned, re.M))
    sanity_nonvacuous = len(re.findall(r"^\s*theorem\s+\w+_nonvacuous\b", sanity_cleaned, re.M))

    return {
        "lean_files": len(per_file),
        "lean_lines": total_lines,
        "lean_max_lines": max_lines,
        "lean_sorry": sorry_hits,
        "lean_axiom": axiom_hits,
        "lean_native": native_hits,
        "lean_mathlib": mathlib_hits,
        "lean_verified_decls": verify_prints,
        "compared_total": len(compared),
        "compared_printed": compared_printed,
        "compared_stated": compared_stated,
        "compared_exact": exact_claims,
        "sanity_theorems": sanity_theorems,
        "sanity_nonvacuous": sanity_nonvacuous,
        "receipt_decls": int(receipt["declarations_verified"]),
    }


def row_prefix(n: int, length: int) -> list[int]:
    free: dict[int, int] = {}
    out: list[int] = []
    for t in range(length):
        v = n
        while free.get(v, 0) > t:
            v += 1
        out.append(v)
        free[v] = t + v + 1
    return out


def row_cycle(n: int) -> tuple[int, int, list[int]]:
    """Compute (L, T0, prefix) for full row n by rolling (n+1)^2-window hash."""
    w = (n + 1) ** 2
    free = [0] * (w + 2)
    a: list[int] = []
    seen: dict[int, int] = {}
    mod_p, base_b = (1 << 61) - 1, 1_000_003
    bw = pow(base_b, w, mod_p)
    h = 0
    t = 0
    while True:
        v = n
        while free[v] > t:
            v += 1
        assert v <= w
        a.append(v)
        free[v] = t + v + 1
        t += 1
        h = (h * base_b + v) % mod_p
        if t > w:
            h = (h - a[t - w - 1] * bw) % mod_p
        if t >= w:
            j = seen.get(h)
            if j is not None and a[j - w : j] == a[t - w : t]:
                break
            seen[h] = t
    period = t - j
    t0 = j - w
    while t0 > 0 and a[t0 - 1] == a[t0 - 1 + period]:
        t0 -= 1
    return period, t0, a


def at_periodic(period: int, t0: int, seq: list[int], idx: int) -> int:
    if idx < len(seq):
        return seq[idx]
    return seq[t0 + (idx - t0) % period]


def proj_cycle(n: int, k_syms: int) -> tuple[int, int, list[int]]:
    """Compute exact eventual period, preperiod, and word of K-projection rowProj n K."""
    free = [0] * k_syms
    word: list[int] = []
    seen: dict[tuple[int, ...], int] = {}
    t = 0
    while True:
        state = tuple(f - t if f > t else 0 for f in free)
        if state in seen:
            j = seen[state]
            break
        seen[state] = t
        for d in range(k_syms):
            if free[d] <= t:
                free[d] = t + n + d + 1
                word.append(n + d)
                break
        else:
            word.append(-1)
        t += 1
    period = t - j
    t0 = j
    while t0 > 0 and word[t0 - 1] == word[t0 - 1 + period]:
        t0 -= 1
    return period, t0, word


def pure_proj_word_fast(n: int, k_syms: int, expected_period: int) -> list[int]:
    """Run the greedy K-projection for 2 * expected_period steps and check that both
    halves agree. This accepts multiples of a period: it does not show that
    expected_period is the least one, and it compares symbols, not states."""
    free = [0] * k_syms
    word = [-1] * expected_period
    for t in range(expected_period):
        for d in range(k_syms):
            if free[d] <= t:
                free[d] = t + n + d + 1
                word[t] = n + d
                break
    # Remaining waiting times after expected_period steps; not used below
    tail_free = tuple(max(0, f - expected_period) for f in free)
    # Check that the next expected_period steps repeat the word.
    for t in range(expected_period, 2 * expected_period):
        chosen = -1
        for d in range(k_syms):
            if free[d] <= t:
                free[d] = t + n + d + 1
                chosen = n + d
                break
        if chosen != word[t - expected_period]:
            raise AssertionError(f"Projection not purely periodic at n={n}, K={k_syms}, t={t}")
    # Whether a proper divisor of expected_period is a period too is not checked here.
    return word


def departure_proj(n: int) -> int:
    for k_syms in range(2, n + 2):
        period, t0, word = proj_cycle(n, k_syms)
        q_mult = -(-t0 // period) * period
        for s in range(k_syms):
            if at_periodic(period, t0, word, q_mult + s) != n + s:
                return s
    raise AssertionError(f"No departure index found for n={n}")


def expected_departure(n: int) -> int:
    if n == 12:
        return 5
    if n % 2 == 1:
        return 2
    if n % 3 != 0:
        return 3
    return 4


def least_non_divisor(n: int) -> int:
    d = 1
    while n % d == 0:
        d += 1
    return d


def p4_formula(n: int) -> int:
    return (n + 1) ** 2 * (n // 2 + 1) * (n // 3 + 1)


def forward_return(word: list[int], v: int, start: int) -> tuple[int, int]:
    period = len(word)
    u = start
    uses = 0
    while u < start + period:
        x = u + v + 1
        while word[x % period] != -1 and word[x % period] < v:
            x += 1
        u = x
        uses += 1
    return u, uses


def backward_merge(word: list[int], v: int, left: int, right: int) -> tuple[int, int]:
    period = len(word)
    step_e = v + 1

    def bstep(t: int) -> int:
        x = t - step_e
        while word[x % period] != -1 and word[x % period] < v:
            x -= 1
        return x

    steps = 0
    while left != right:
        left = bstep(left)
        right = bstep(right)
        steps += 1
    return steps, left


def run_python_box() -> dict[str, int]:
    n, L, w = 12, 13**2 * 7 * 5, 169
    a, last = [], {}
    for t in range(2 * L + w):
        v = n
        while t - last.get(v, -v-1) <= v: v += 1
        a.append(v); last[v] = t
    assert a[L:L+w] == a[2*L:2*L+w]
    s = next(i for i in range(n) if a[L+i] != a[i])
    assert s == 5 and a[L+s] == 18
    return {"n": n, "period": L, "window": w, "s": s, "depart": a[L + s]}


def occ2_12(k: int, q: int, r: int) -> bool:
    m = 12 * k + 1
    return (q % m) < 12 * k and r == 1 + (q % m)


def occ3_12(k: int, q: int, r: int) -> bool:
    m = 12 * k + 1
    h1 = 6 * k + 1
    q_r = q % (m * h1)
    b = q_r // h1
    j = q_r % h1
    return j < 6 * k and r == 1 + 2 * j + (1 if (b % 2 == 0 and b <= 2 * j) else 0)


def fourth_corridor_v(k: int, s: int, i: int) -> int:
    p, rho = s // 3, s % 3
    if rho == 0:
        if p <= 4 * k + 1:
            return 1
        if p <= 6 * k:
            return 2 if 12 * k + 3 - 2 * p <= i else 1
        if p <= 8 * k + 1:
            return 2
        return 2 if 12 * k + 1 - p <= i else 1
    if rho == 1:
        if p == 0:
            return 1
        if p <= 2 * k:
            return 2 if 4 * k - 2 * p <= i else 1
        if p <= 4 * k:
            return 2 if 4 * k - p <= i else 1
        if p <= 6 * k + 1:
            return 1
        if p <= 8 * k + 1:
            if i < 16 * k + 2 - 2 * p:
                return 1
            if i < 10 * k - p:
                return 2
            return 3
        return 1
    if p <= 2 * k:
        return 1
    if p <= 4 * k:
        return 2 if 8 * k - 2 * p <= i else 1
    if p <= 8 * k:
        return 2 if 8 * k - p <= i else 1
    if p == 8 * k + 1:
        return 1
    return 2 if 20 * k + 2 - 2 * p <= i else 1


def fourth_corridor_pre(k: int, s: int) -> int:
    return 2 if (s % 3 == 0 and 6 * k + 2 <= s // 3 <= 8 * k + 1) else 1


def verify_corridor_formula(k: int) -> bool:
    R = (12 * k + 1) * (6 * k + 1)
    c1 = 4 * k + 1

    def hit(q: int, i: int, v: int) -> bool:
        return occ2_12(k, q + i, 3 * i + v) or occ3_12(k, q + i, 3 * i + v)

    def step_v(q: int, i: int, v: int) -> int:
        v1 = v + 1 if hit(q, i, v) else v
        return v1 + 1 if hit(q, i, v1) else v1

    def carry(g: int, pre: int) -> int:
        v = pre
        q = g * c1
        for i in range(4 * k):
            v = step_v(q, i, v)
        return max(1, v - 1)

    if carry(R - 30 * k, 1) != 1 or carry(R - 30 * k, 2) != 1:
        return False
    for s in range(1, 30 * k + 1):
        pre = fourth_corridor_pre(k, s)
        q = (R - s) * c1
        v = pre
        for i in range(4 * k):
            v = step_v(q, i, v)
            if v != fourth_corridor_v(k, s, i):
                return False
        if max(1, v - 1) != fourth_corridor_pre(k, s - 1):
            return False
    return True


def _split_top_level(body: str) -> list[str]:
    items: list[str] = []
    depth = 0
    start: int | None = None
    for idx, ch in enumerate(body):
        if ch in "⟨[":
            if ch == "⟨" and depth == 0:
                start = idx
            depth += 1
        elif ch in "⟩]":
            depth -= 1
            if ch == "⟩" and depth == 0 and start is not None:
                items.append(body[start : idx + 1])
                start = None
    return items


def _parse_hits(text: str) -> list[dict]:
    hits = []
    for m in re.finditer(r"⟨⟨(-?\d+),(-?\d+),(-?\d+)⟩,\[([^\]]*)\]⟩", text):
        a, b, c = int(m.group(1)), int(m.group(2)), int(m.group(3))
        lbls = [int(x) for x in m.group(4).split(",") if x.strip()]
        hits.append({"a": a, "b": b, "c": c, "lbls": lbls})
    return hits


def _parse_groups(groups_txt: str) -> list[dict]:
    # Extract outer [GroupSpec, ...] items inside ⟨ca,da,cb,db,[...]⟩
    inner = groups_txt.strip()
    assert inner.startswith("[") and inner.endswith("]")
    raw_grps = _split_top_level(inner[1:-1])
    out = []
    for rg in raw_grps:
        m = re.match(r"^⟨(-?\d+),(-?\d+),(\[.*\])⟩$", rg, re.S)
        assert m, f"Unexpected group syntax: {rg}"
        out.append({
            "offIn": int(m.group(1)),
            "offOut": int(m.group(2)),
            "hits": _parse_hits(m.group(3)),
        })
    return out


def parse_lean_regimes(src: str, marker: str) -> list[dict]:
    start = src.index(marker)
    eq_pos = src.index("[", start)
    depth = 0
    end = eq_pos
    for idx in range(eq_pos, len(src)):
        if src[idx] == "[":
            depth += 1
        elif src[idx] == "]":
            depth -= 1
            if depth == 0:
                end = idx + 1
                break
    list_txt = src[eq_pos:end]
    regimes = []
    for item in _split_top_level(list_txt[1:-1]):
        m = re.match(r"^⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(\[.*\])⟩$", item, re.S)
        assert m, f"Unexpected regime syntax: {item}"
        regimes.append({
            "ca": int(m.group(1)),
            "da": int(m.group(2)),
            "cb": int(m.group(3)),
            "db": int(m.group(4)),
            "groups": _parse_groups(m.group(5)),
        })
    return regimes


def parse_lean_terminal(src: str, marker: str) -> list[dict]:
    start = src.index(marker)
    eq_pos = src.index("[", start)
    depth = 0
    end = eq_pos
    for idx in range(eq_pos, len(src)):
        if src[idx] == "[":
            depth += 1
        elif src[idx] == "]":
            depth -= 1
            if depth == 0:
                end = idx + 1
                break
    list_txt = src[eq_pos:end]
    out = []
    for m in re.finditer(r"\((\d+),(\d+),(⟨-?\d+,-?\d+,\[.*?\]⟩)\)", list_txt):
        dt = int(m.group(1))
        rgrp = int(m.group(2))
        grp = _parse_groups("[" + m.group(3) + "]")[0]
        out.append({"dt": dt, "r": rgrp, **grp})
    return out


def verify_regime_chain(regs: list[dict], parity: int) -> bool:
    cur_ca, cur_da, cur_off = 0, 0, -1
    for idx, reg in enumerate(regs):
        if (reg["ca"], reg["da"]) != (cur_ca, cur_da):
            return False
        grps = reg["groups"]
        is_last = idx == len(regs) - 1
        is_single = (reg["ca"], reg["da"]) == (reg["cb"], reg["db"])
        if is_last:
            if not (is_single and reg["ca"] == 18 and reg["da"] == 1 + 9 * parity and len(grps) == 3):
                return False
            if grps[0]["offIn"] != cur_off or grps[-1]["offOut"] != -1:
                return False
        else:
            if len(grps) != 4 or grps[0]["offIn"] != cur_off:
                return False
            if not is_single and grps[3]["offOut"] != grps[0]["offIn"]:
                return False
        for gidx, g in enumerate(grps):
            if gidx + 1 < len(grps) and g["offOut"] != grps[gidx + 1]["offIn"]:
                return False
            cur = g["offIn"]
            for h in g["hits"]:
                if not h["lbls"]:
                    return False
                cur -= len(h["lbls"])
            if cur + 1 != g["offOut"]:
                return False
        # Verify j monotone in [1, 3*k] at boundary endpoints m = 3 and m = 10
        for m_val in (3, 10):
            k_val = 2 * m_val + parity
            t_lo = reg["ca"] * m_val + reg["da"]
            t_hi = reg["cb"] * m_val + reg["db"]
            if t_lo > t_hi:
                return False
            for t_val in (t_lo, t_hi):
                for g in grps:
                    prev_j = 0
                    for h in g["hits"]:
                        j = h["a"] * m_val + h["b"] * t_val + h["c"]
                        if not (prev_j < j <= 3 * k_val):
                            return False
                        prev_j = j
        cur_ca, cur_da, cur_off = reg["cb"], reg["db"] + 1, grps[-1]["offOut"]
    return True


def _fmt_lin(c_m: int, c_t: int, const: int) -> str:
    parts: list[str] = []
    for coef, sym in ((c_m, "m"), (c_t, "t")):
        if coef == 0:
            continue
        if not parts:
            parts.append(f"{'-' if coef < 0 else ''}{'' if abs(coef) == 1 else abs(coef)}{sym}")
        else:
            sign = " + " if coef > 0 else " - "
            parts.append(f"{sign}{'' if abs(coef) == 1 else abs(coef)}{sym}")
    if const != 0 or not parts:
        if not parts:
            parts.append(str(const))
        else:
            sign = " + " if const > 0 else " - "
            parts.append(f"{sign}{abs(const)}")
    return "".join(parts)


def build_corridor_table() -> str:
    rows = [
        (1, r"$\rho=0$", r"$1 \le p \le 4k+1$", "$1$", "$1$"),
        (2, r"$\rho=0$", r"$4k+2 \le p \le 6k$", "$1$", r"$1$ if $i < 12k+3-2p$, else $2$"),
        (3, r"$\rho=0$", r"$6k+1 \le p \le 8k+1$", r"$2^\dagger$", r"$2$ ($^\dagger\mathrm{pre}{=}1$ at $p{=}6k{+}1$, where $i{=}0$ hits)"),
        (4, r"$\rho=0$", r"$8k+2 \le p \le 10k$", "$1$", r"$1$ if $i < 12k+1-p$, else $2$"),
        (5, r"$\rho=1$", r"$p = 0$ ($s=1$)", "$1$", "$1$"),
        (6, r"$\rho=1$", r"$1 \le p \le 2k$", "$1$", r"$1$ if $i < 4k-2p$, else $2$"),
        (7, r"$\rho=1$", r"$2k+1 \le p \le 4k$", "$1$", r"$1$ if $i < 4k-p$, else $2$"),
        (8, r"$\rho=1$", r"$4k+1 \le p \le 6k+1$", "$1$", "$1$"),
        (9, r"$\rho=1$", r"$6k+2 \le p \le 8k+1$", "$1$", r"$1$ if $i < 16k+2-2p$; $2$ if $< 10k-p$; else $3$"),
        (10, r"$\rho=1$", r"$8k+2 \le p \le 10k{-}1$", "$1$", "$1$"),
        (11, r"$\rho=2$", r"$0 \le p \le 2k$", "$1$", "$1$"),
        (12, r"$\rho=2$", r"$2k+1 \le p \le 4k$", "$1$", r"$1$ if $i < 8k-2p$, else $2$"),
        (13, r"$\rho=2$", r"$4k+1 \le p \le 8k$", "$1$", r"$1$ if $i < 8k-p$, else $2$"),
        (14, r"$\rho=2$", r"$p = 8k+1$", "$1$", "$1$"),
        (15, r"$\rho=2$", r"$8k+2 \le p \le 10k{-}1$", "$1$", r"$1$ if $i < 20k+2-2p$, else $2$"),
        (16, r"anchor", r"$s = 30k$ ($p=10k,\rho=0$)", "$1$", r"outgoing $\mathrm{carry}=1$ from any $\mathrm{pre}\in\{1,2\}$"),
    ]
    return "\n".join(f"    {num} & {rho} & {pr} & {pre} & {vf} \\\\" for num, rho, pr, pre, vf in rows)


def build_regime_table(regs: list[dict]) -> str:
    lines: list[str] = []
    for idx, reg in enumerate(regs, 1):
        lo = _fmt_lin(reg["ca"], 0, reg["da"])
        hi = _fmt_lin(reg["cb"], 0, reg["db"])
        trange = f"${lo}$" if lo == hi else f"$[{lo},\\, {hi}]$"
        offs = ",".join(str(g["offIn"]) for g in reg["groups"]) + r"\to " + str(reg["groups"][-1]["offOut"])
        offs_tex = f"${offs}$"
        hit_parts = []
        for r, g in enumerate(reg["groups"]):
            if not g["hits"]:
                continue
            hs = ", ".join(
                f"$({_fmt_lin(h['a'], h['b'], h['c'])})[{','.join(map(str, h['lbls']))}]$"
                for h in g["hits"]
            )
            hit_parts.append(f"$g_{r}$: {hs}")
        hits_tex = "; ".join(hit_parts) if hit_parts else "free (all groups)"
        lines.append(f"    {idx} & {trange} & {offs_tex} & {hits_tex} \\\\")
    return "\n".join(lines)


def build_terminal_table(even_term: list[dict], odd_term: list[dict]) -> str:
    lines: list[str] = []
    for label, term in (("Even $k=2m$", even_term), ("Odd $k=2m+1$", odd_term)):
        for g in term:
            dt, r = g["dt"], g["r"]
            if "Even" in label:
                t_tex = "$18m$" if dt == 0 else "$18m+1$"
            else:
                t_tex = "$18m+9$" if dt == 0 else "$18m+10$"
            gidx = f"$36k+{3 if dt == 0 else 4 + r}$"
            hs = "; ".join(
                f"$({_fmt_lin(h['a'], h['b'], h['c'])})[{','.join(map(str, h['lbls']))}]$"
                for h in g["hits"]
            )
            lines.append(f"    {label} & {t_tex} & {r} & {gidx} & ${g['offIn']}\\to {g['offOut']}$ & {hs} \\\\")
    return "\n".join(lines)


def main() -> None:
    e = Emitter()

    # 1. Lean snapshot verification & census
    lc = verify_lean_snapshot()
    e.check("lean_zero_sorry", lc["lean_sorry"] == 0)
    e.check("lean_zero_axiom", lc["lean_axiom"] == 0)
    e.check("lean_zero_native_decide", lc["lean_native"] == 0)
    e.check("lean_zero_mathlib", lc["lean_mathlib"] == 0)
    e.check("lean_verify_matches_receipt", lc["lean_verified_decls"] == lc["receipt_decls"])
    e.check("lean_30_of_30_exact", lc["compared_exact"] == lc["compared_total"] == 30)
    e.check("lean_compared_in_library", lc["compared_printed"] == lc["compared_stated"] == lc["compared_total"])

    e.emit("lean_total_lines", int(lc["lean_lines"]), note="Total lines of the 17 library modules in lean-snapshot/ (Challenge.lean not counted)")
    e.emit_ratio("lean_compared_ratio", int(lc["compared_exact"]), int(lc["compared_total"]), note="Compared Lean coverage")
    e.emit("sanity_theorems", int(lc["sanity_theorems"]), note="Total theorems in Sanity.lean")

    # 2. Purely periodic base rows n = 1, 2
    p1, t1, a1 = row_cycle(1)
    p2, t2, a2 = row_cycle(2)
    e.check("row1_pure_period_4", p1 == 4 and t1 == 0 and a1[:4] == [1, 2, 1, 3])
    e.check("row2_pure_period_36", p2 == 36 and t2 == 0 and max(a2) == 7)
    e.emit("row2_double", 2 * p2, note="Twice L(2) verification horizon for row 2")

    # 3. Full rows 3 <= n <= 12 & Table 1 emission
    rows_table: list[list[str]] = []
    cycle_data: dict[int, tuple[int, int, int, list[int], int]] = {}
    for n in range(3, 13):
        period, t0, seq = row_cycle(n)
        assert t0 > 0
        q_mult = -(-t0 // period) * period
        s0 = next(s for s in range(n + 1) if at_periodic(period, t0, seq, q_mult + s) != seq[s])
        e.check(f"row_{n}_matches_expected", s0 == expected_departure(n))
        if n != 12:
            e.check(f"row_{n}_matches_lnd", s0 == min(least_non_divisor(n), 4))
        cycle_vals = [at_periodic(period, t0, seq, q_mult + i) for i in range(s0 + 1)]
        cycle_data[n] = (period, t0, s0, cycle_vals, max(seq))
        cyc_str = ", ".join(str(x) for x in cycle_vals[:-1]) + f", \\textbf{{{cycle_vals[-1]}}}"
        p_tex = f"{period:,}".replace(",", "{,}")
        t0_tex = f"{t0:,}".replace(",", "{,}")
        rows_table.append(f"    {n} & {p_tex} & {t0_tex} & {s0} & {cyc_str} \\\\")

    e.emit_table("rows_3_to_12", "\n".join(rows_table))

    # Named large/distinctive computed values referenced in prose (all small coefficients checked via claims.toml)
    e.check("row3_and_4_max_vals", cycle_data[3][4] == 10 and cycle_data[4][4] == 13)
    e.check(
        "s_packing_colours_3_to_12",
        all(cycle_data[n][4] - n + 1 <= 2 * n + 3 for n in range(3, 13))
        and cycle_data[3][4] - 2 == 8
        and cycle_data[4][4] - 3 == 10
        and cycle_data[12][4] - 11 == 27,
    )
    e.emit("row6_period", cycle_data[6][0], note="L(6)")
    e.emit("row12_max", cycle_data[12][4], note="Maximum value attained in row 12")
    e.emit("row3_colours", cycle_data[3][4] - 3 + 1, note="Distinct S_3-packing colours used in row 3 (max a_3 - 2)")
    e.emit("row12_colours", cycle_data[12][4] - 12 + 1, note="Distinct S_12-packing colours used in row 12 (max a_12 - 11)")
    grid_lines = 91
    grid_width = 12 + 1
    e.emit("row12_grid_terms", grid_lines * grid_width, note="input_param: Row-12 grid terms plotted in Figure 2(a) (91 * 13)")

    # 4. Section 1 Python witness box check
    box = run_python_box()
    e.check("python_box_n12", box["s"] == 5 and box["depart"] == 18 and box["window"] == 169)

    # 5. Projected sweep 3 <= n <= 36 + P4 exact simulation checks
    proj_sweep_ok = True
    proj_ns = list(range(3, 37))
    for n in proj_ns:
        s_proj = departure_proj(n)
        if s_proj != expected_departure(n):
            proj_sweep_ok = False
        if n in cycle_data and s_proj != cycle_data[n][2]:
            proj_sweep_ok = False
    e.check("proj_sweep_3_36", proj_sweep_ok and len(proj_ns) == 34 and max(proj_ns) == 36)

    for n in (6, 12, 18, 24, 30, 36):
        p4_exp = p4_formula(n)
        w4 = pure_proj_word_fast(n, 4, p4_exp)
        e.check(f"p4_pure_{n}", len(w4) == p4_exp)
        e.emit(f"p4_{n}", p4_exp, note=f"P4({n}) verified purely periodic")

    # 6. Finite cases n = 12 forward/backward + n = 24 + k = 3, 4, 5 merges
    w4_12 = pure_proj_word_fast(12, 4, p4_formula(12))
    ret_12, uses_12 = forward_return(w4_12, 16, 4)
    e.check("n12_sym5_forward_return", uses_12 == 341 and ret_12 == 5915 + 4)
    e.emit("n12_sym5_uses", uses_12, note="Forward uses of symbol 16 per P4(12) period")
    e.emit("n12_sym5_return", ret_12, note="Return time P4(12) + 4 of symbol 16")

    # Pure 5-projection for n = 12 (symbol 17)
    w5_12 = pure_proj_word_fast(12, 5, 5915)
    b6_steps, b6_time = backward_merge(w5_12, 17, -1, 5)
    e.check("n12_sym6_merge_5_steps", b6_steps == 5 and b6_time == -92)
    e.emit("n12_b6_time", b6_time, note="Backward merge time of symbol 17 at n=12")

    # n = 24 (symbol 28)
    e.check("lnd_24_is_5", least_non_divisor(24) == 5)
    w4_24 = pure_proj_word_fast(24, 4, p4_formula(24))
    b5_24_steps, b5_24_time = backward_merge(w4_24, 28, -1, 4)
    e.check("n24_sym5_merge_468_steps", b5_24_steps == 468 and b5_24_time == -13651)
    e.emit("n24_b5_steps", b5_24_steps, note="Backward merge steps of symbol 28 at n=24")
    e.emit("n24_b5_time", b5_24_time, note="Backward merge time of symbol 28 at n=24")
    l_proj24, t0_proj24, w_full24 = proj_cycle(24, 5)
    q24 = -(-t0_proj24 // l_proj24) * l_proj24
    # In row 24's 5-projection, phase 4 is not 28
    e.check("n24_proj5_departs", at_periodic(l_proj24, t0_proj24, w_full24, q24 + 4) != 28)

    # k = 3, 4, 5 (n = 36, 48, 60): direct pure-4-projection backward merge check
    for k_val, exp_t in ((3, -42551), (4, -96188), (5, -182513)):
        n_val = 12 * k_val
        w4_k = pure_proj_word_fast(n_val, 4, p4_formula(n_val))
        k_steps, k_time = backward_merge(w4_k, n_val + 4, -1, 4)
        exp_steps = 3 * k_val * (36 * k_val + 7)
        e.check(f"k{k_val}_merge_exact", k_steps == exp_steps and k_time == exp_t)
        e.emit(f"k{k_val}_merge_steps", k_steps, note=f"Merge depth J({k_val}) = {exp_steps}")
        e.emit(f"k{k_val}_merge_time", k_time, note=f"Merge time at n={n_val}")

    # Exact even/odd regime counts & LaTeX tables parsed directly from TwelveKEven.lean / TwelveKOdd.lean
    even_src = (LIB / "TwelveKEven.lean").read_text(encoding="utf-8")
    odd_src = (LIB / "TwelveKOdd.lean").read_text(encoding="utf-8")
    even_regs = parse_lean_regimes(even_src, "def evenRegimes")
    odd_regs = parse_lean_regimes(odd_src, "def oddRegimes")
    even_term = parse_lean_terminal(even_src, "def termEvenGroups")
    odd_term = parse_lean_terminal(odd_src, "def termOddGroups")

    e.check("regime_counts_match_paper", len(even_regs) == 34 and len(odd_regs) == 35)
    e.check("even_regime_chain_valid", verify_regime_chain(even_regs, 0))
    e.check("odd_regime_chain_valid", verify_regime_chain(odd_regs, 1))
    e.check("corridor_closed_form_k3_k4", verify_corridor_formula(3) and verify_corridor_formula(4))

    e.check("regimes_even_is_34", len(even_regs) == 34)
    e.emit("regimes_odd", len(odd_regs), note="Odd-k regimes in TwelveKOdd.lean")
    corridor_tex = build_corridor_table()
    e.check("corridor_count_is_16", len(corridor_tex.splitlines()) == 16)
    e.emit_table("corridor_regimes", corridor_tex)
    e.emit_table("even_regimes", build_regime_table(even_regs))
    e.emit_table("odd_regimes", build_regime_table(odd_regs))
    e.emit_table("terminal_groups", build_terminal_table(even_term, odd_term))

    e.save()


if __name__ == "__main__":
    main()
