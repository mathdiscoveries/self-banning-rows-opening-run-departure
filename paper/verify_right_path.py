#!/usr/bin/env python3
"""
Checker of the right path and of the last group for first-merge optimality:
for n = 12k (k >= 3) the two backward paths first meet after exactly
N(n) = n(3n + 7)/4 = 3k(36k + 7) steps.

What it checks, by exact integer arithmetic on right_path_cert.json:
  - k = 3..10: it runs both paths, from -1 and from 4, and finds them apart
    after N - 1 steps and equal after N steps.
  - k >= 11 (odd k >= 11, even k >= 12), by symbols: every block of the right
    path, and the last group 36k + 6, where a left path that enters at offset
    -2 meets no blocked place and the right path entering at -1 meets one, at
    its last step.
For k >= 11 it takes the left path as given: that this path enters the last
group at offset -2, and that the paths have merged at step N, is in the paper
(tables of left-path regimes) and in the Lean library. The certificate also
holds a row for k = 11, which is not run.

No floats, no external solver, no import from the program that made the
certificate. Exits 0 if all these checks pass and 1 otherwise.
"""

import argparse
import json
import os
import sys
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple


class VerifyError(Exception):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


@dataclass(frozen=True)
class Aff:
    cu: int
    cv: int
    c0: int

    def __add__(self, other):
        if isinstance(other, int):
            return Aff(self.cu, self.cv, self.c0 + other)
        return Aff(self.cu + other.cu, self.cv + other.cv, self.c0 + other.c0)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, int):
            return Aff(self.cu, self.cv, self.c0 - other)
        return Aff(self.cu - other.cu, self.cv - other.cv, self.c0 - other.c0)

    def __rsub__(self, other):
        if isinstance(other, int):
            return Aff(-self.cu, -self.cv, other - self.c0)
        return other.__sub__(self)

    def __neg__(self):
        return Aff(-self.cu, -self.cv, -self.c0)

    def __mul__(self, scalar: int):
        return Aff(self.cu * scalar, self.cv * scalar, self.c0 * scalar)

    def __rmul__(self, scalar: int):
        return self.__mul__(scalar)

    def eval(self, u: int, v: int) -> int:
        return self.cu * u + self.cv * v + self.c0


@dataclass(frozen=True)
class Dom:
    V1: int
    V0: int
    k_aff: Aff
    a_aff: Aff

    def __post_init__(self):
        require(self.V1 >= 0 and self.V0 >= 0, "Invalid Dom bounds")
        require(self.k_aff.cv == 0, "k_aff must not depend on v")

    def ge0(self, e: Aff) -> bool:
        return (
            e.c0 >= 0
            and e.cu >= 0
            and (e.c0 + e.cv * self.V0) >= 0
            and (e.cu + e.cv * self.V1) >= 0
        )

    def gt0(self, e: Aff) -> bool:
        return self.ge0(e - 1)

    def le0(self, e: Aff) -> bool:
        return self.ge0(-e)

    def lt0(self, e: Aff) -> bool:
        return self.ge0(-e - 1)

    def eq0(self, e: Aff) -> bool:
        return self.ge0(e) and self.le0(e)

    def subst(self, u_e: Aff, v_e: Aff, new_V1: int, new_V0: int) -> "Dom":
        def sub(e: Aff) -> Aff:
            return e.cu * u_e + e.cv * v_e + e.c0
        return Dom(new_V1, new_V0, sub(self.k_aff), sub(self.a_aff))


def strict_divmod_linear(dom: Dom, expr: Aff, mod_aff: Aff) -> Tuple[int, Aff]:
    m0 = mod_aff.eval(0, 0)
    require(m0 > 0 and dom.gt0(mod_aff), "mod_aff must be positive")
    q = expr.eval(0, 0) // m0
    rem = expr - q * mod_aff
    require(dom.ge0(rem) and dom.lt0(rem - mod_aff), "Leaf divmod not constant")
    return q, rem


def strict_mod_const(dom: Dom, expr: Aff, d: int) -> int:
    require(expr.cu % d == 0 and expr.cv % d == 0, f"Leaf mod {d} not constant")
    return expr.c0 % d


def strict_div_exact(dom: Dom, expr: Aff, d: int) -> Tuple[bool, Optional[Aff]]:
    if strict_mod_const(dom, expr, d) != 0:
        return False, None
    return True, Aff(expr.cu // d, expr.cv // d, expr.c0 // d)


def strict_ge0(dom: Dom, expr: Aff) -> bool:
    if dom.ge0(expr):
        return True
    if dom.lt0(expr):
        return False
    raise VerifyError(f"Leaf sign indeterminate: {expr}")


def strict_eq(dom: Dom, e1: Aff, e2: Aff) -> bool:
    d = e1 - e2
    if dom.eq0(d):
        return True
    if dom.gt0(d) or dom.lt0(d):
        return False
    raise VerifyError(f"Leaf equality indeterminate: {d}")


def verify_partition_tree(dom: Dom, node: Dict[str, Any], check_leaf_fn) -> int:
    require(isinstance(node, dict) and "t" in node, "Malformed tree node")
    tag = node["t"]
    if tag == "L":
        check_leaf_fn(dom, node.get("d"))
        return 1
    if tag == "U":
        d = node["d"]
        children = node["c"]
        require(isinstance(d, int) and d >= 2, "Invalid u_mod modulus")
        require(isinstance(children, list) and len(children) == d, f"u_mod expected {d} children, got {len(children)}")
        return sum(
            verify_partition_tree(
                dom.subst(Aff(d, 0, r), Aff(0, 1, 0), dom.V1 * d, dom.V1 * r + dom.V0),
                ch, check_leaf_fn,
            )
            for r, ch in enumerate(children)
        )
    if tag == "V":
        d = node["d"]
        children = node["c"]
        require(isinstance(d, int) and d >= 2, "Invalid v_mod modulus")
        if dom.V1 == 0 and dom.V0 == 0:
            require(isinstance(children, list) and len(children) == 1, "v_mod singleton needs 1 child")
            return verify_partition_tree(dom, children[0], check_leaf_fn)
        require(dom.V1 % d == 0, "v_mod requires V1 % d == 0")
        expected_subs = []
        for r in range(d):
            new_V1 = dom.V1 // d
            new_V0 = (dom.V0 - r) // d
            if new_V0 >= 0:
                expected_subs.append(dom.subst(Aff(1, 0, 0), Aff(0, d, r), new_V1, new_V0))
            else:
                require(new_V1 == 0, "v_mod dropped non-empty branch")
        require(isinstance(children, list) and len(children) == len(expected_subs), "v_mod child count mismatch")
        return sum(verify_partition_tree(sub, ch, check_leaf_fn) for sub, ch in zip(expected_subs, children))
    if tag == "C":
        p = node["p"]
        children = node["c"]
        require(isinstance(p, list) and len(p) == 2 and isinstance(children, list) and len(children) == 2, "Bad v_cut")
        c1, c0 = p[0], p[1]
        C_aff = Aff(c1, 0, c0)
        V_aff = Aff(dom.V1, 0, dom.V0)
        require(dom.gt0(C_aff) and dom.ge0(V_aff - C_aff), f"v_cut C={p} out of range for V=({dom.V1},{dom.V0})")
        lower = Dom(c1, c0 - 1, dom.k_aff, dom.a_aff)
        upper = dom.subst(Aff(1, 0, 0), Aff(c1, 1, c0), dom.V1 - c1, dom.V0 - c0)
        return verify_partition_tree(lower, children[0], check_leaf_fn) + verify_partition_tree(upper, children[1], check_leaf_fn)
    raise VerifyError(f"Unknown node tag {tag}")


class StrictSymW:
    def __init__(self, dom: Dom):
        self.dom = dom
        self.k = dom.k_aff
        self.a = dom.a_aff
        self.m = 12 * self.k + 1
        self.h = 6 * self.k
        self.hp1 = 6 * self.k + 1
        self.c = 4 * self.k
        self.cp1 = 4 * self.k + 1
        self.d = 3 * self.k

    def sym2_pos_offset(self, r_phase: int, delta_q: Aff) -> Optional[Aff]:
        _, qm = strict_divmod_linear(self.dom, -3 * self.a - r_phase * (3 * self.k + 1) + delta_q, self.m)
        return None if strict_eq(self.dom, qm, self.m - 1) else qm + 1

    def sym3_pos_offset(self, r_phase: int, delta_q: Aff) -> Optional[Aff]:
        q3, j = strict_divmod_linear(self.dom, -2 * self.a - r_phase * (3 * self.k + 1) + delta_q, self.hp1)
        if strict_eq(self.dom, j, self.h):
            return None
        _, b = strict_divmod_linear(self.dom, -2 * self.a + q3, self.m)
        b_even = (strict_mod_const(self.dom, b, 2) == 0)
        extra = 1 if (b_even and strict_ge0(self.dom, 2 * j - b)) else 0
        return 2 * j + (1 + extra)

    def _group4_hits(self, f_shift: int):
        _, u = strict_divmod_linear(self.dom, -2 * self.a + f_shift * self.cp1, self.m)
        q3, x0 = strict_divmod_linear(self.dom, -self.a + f_shift * self.cp1, self.hp1)
        _, b0 = strict_divmod_linear(self.dom, -2 * self.a + q3, self.m)
        b0_even = (strict_mod_const(self.dom, b0, 2) == 0)
        hits: Dict[int, List[Aff]] = {1: [], 2: [], 3: []}
        for v in (1, 2, 3):
            num = u + (1 - v)
            if strict_ge0(self.dom, num):
                ok, i_aff = strict_div_exact(self.dom, num, 2)
                if ok and strict_ge0(self.dom, (self.c - 1) - i_aff):
                    hits[v].append(i_aff)
            for d3 in (0, 1):
                if d3 == 1 and not b0_even:
                    continue
                i_aff = 2 * x0 + (1 + d3 - v)
                if strict_ge0(self.dom, i_aff) and strict_ge0(self.dom, (self.c - 1) - i_aff):
                    J = x0 + i_aff
                    if strict_ge0(self.dom, (self.h - 1) - J):
                        actual_d = 1 if (b0_even and strict_ge0(self.dom, 2 * J - b0)) else 0
                        if actual_d == d3 and not any(strict_eq(self.dom, prev, i_aff) for prev in hits[v]):
                            hits[v].append(i_aff)
        for v in (1, 2, 3):
            arr = hits[v]
            for i in range(len(arr)):
                for j in range(i + 1, len(arr)):
                    if not strict_ge0(self.dom, arr[j] - arr[i]):
                        arr[i], arr[j] = arr[j], arr[i]
            hits[v] = arr
        return hits[1], hits[2], hits[3]

    def _group4_trans(self, f_shift: int) -> Tuple[int, int]:
        h1, h2, _ = self._group4_hits(f_shift)
        has2 = len(h2) > 0
        has12 = bool(h1 and h2 and strict_ge0(self.dom, h2[-1] - h1[0]))
        return (2 if has12 else 1, 2 if has2 else 1)

    def _group4_input(self, f_shift: int) -> int:
        cur = f_shift
        for _ in range(10):
            o1, o2 = self._group4_trans(cur - 1)
            if o1 == o2:
                return o1
            cur -= 1
        raise VerifyError("group4_input exceeded 10 steps")

    def sym4_pos_offset(self, r_phase: int, delta_q: Aff) -> Optional[Aff]:
        q4, i = strict_divmod_linear(self.dom, -self.a - r_phase * (3 * self.k + 1) + delta_q, self.cp1)
        if strict_eq(self.dom, i, self.c):
            return None
        x = self._group4_input(q4)
        h1, h2, _ = self._group4_hits(q4)
        v = x
        if v == 1:
            if h1 and strict_ge0(self.dom, i - h1[0]):
                i1 = h1[0]
                v = 2
                for h2_i in h2:
                    if strict_ge0(self.dom, h2_i - i1) and strict_ge0(self.dom, i - h2_i):
                        v = 3
                        break
        else:
            if h2 and strict_ge0(self.dom, i - h2[0]):
                v = 3
        return 3 * i + v

    def who_blocks_qr(self, r_phase: int, delta_q: Aff, r_box: Aff) -> int:
        if strict_eq(self.dom, r_box, Aff(0, 0, 0)):
            return 1
        p2 = self.sym2_pos_offset(r_phase, delta_q)
        if p2 is not None and strict_eq(self.dom, r_box, p2):
            return 2
        p3 = self.sym3_pos_offset(r_phase, delta_q)
        if p3 is not None and strict_eq(self.dom, r_box, p3):
            return 3
        p4 = self.sym4_pos_offset(r_phase, delta_q)
        if p4 is not None and strict_eq(self.dom, r_box, p4):
            return 4
        return 0

    def who_blocks_offset(self, r_phase: int, delta_q_base: Aff, delta_r: Aff) -> int:
        carry, r_box = strict_divmod_linear(self.dom, delta_r, self.m)
        return self.who_blocks_qr(r_phase, delta_q_base + carry, r_box)

    def next_hit(self, r_phase: int, s: int, j_lo: Aff, j_hi: Aff) -> Optional[Aff]:
        require(-6 <= s <= 4, f"Offset s={s} outside certified range")
        if not strict_ge0(self.dom, j_hi - j_lo):
            return None
        best_j: Optional[Aff] = None

        def try_cand(jc: Aff, w: int):
            nonlocal best_j
            if not (strict_ge0(self.dom, jc - j_lo) and strict_ge0(self.dom, j_hi - jc)):
                return
            if best_j is not None and strict_ge0(self.dom, jc - best_j):
                return
            r_box = s + w * self.m - 4 * jc
            if not (strict_ge0(self.dom, r_box) and strict_ge0(self.dom, (self.m - 1) - r_box)):
                return
            if self.who_blocks_qr(r_phase, -jc - w, r_box) != 0:
                best_j = jc

        for w in (0, 1, 2):
            if not strict_ge0(self.dom, (s + w * self.m) - 4 * j_lo):
                continue
            if not strict_ge0(self.dom, 4 * j_hi - (s + (w - 1) * self.m + 1)):
                continue
            ok1, jc1 = strict_div_exact(self.dom, w * self.m + s, 4)
            if ok1:
                try_cand(jc1, w)
            _, u2 = strict_divmod_linear(self.dom, -3 * self.a - r_phase * (3 * self.k + 1) - w, self.m)
            for c2 in (0, 1):
                ok2, jc2 = strict_div_exact(self.dom, (w - c2) * self.m + (s - 1) - u2, 3)
                if ok2:
                    try_cand(jc2, w)
            _, x3 = strict_divmod_linear(self.dom, -2 * self.a - r_phase * (3 * self.k + 1) - w, self.hp1)
            for c3 in (0, 1):
                for d3 in (0, 1):
                    ok3, jc3 = strict_div_exact(self.dom, w * self.m + (s - 1 - d3) - 2 * (x3 + c3 * self.hp1), 2)
                    if ok3:
                        try_cand(jc3, w)
            _, I4 = strict_divmod_linear(self.dom, -self.a - r_phase * (3 * self.k + 1) - w, self.cp1)
            for c4 in (0, 1):
                base4 = w * self.m + s - 3 * (I4 + c4 * self.cp1)
                for v4 in (1, 2, 3):
                    try_cand(base4 - v4, w)
        return best_j

    def W_sym_with_hits(self, r_phase: int, s_in: int) -> Tuple[int, List[Tuple[Aff, int, List[int]]]]:
        s = s_in
        j = Aff(0, 0, 1)
        hits = []
        for _ in range(10):
            hj = self.next_hit(r_phase, s, j, self.d)
            if hj is None:
                return s + 1, hits
            post = 0
            syms = []
            while True:
                b = self.who_blocks_offset(r_phase, -hj, s - 4 * hj - post)
                if b == 0:
                    break
                syms.append(b)
                post += 1
                require(post <= 8, "Too many consecutive blocked boxes")
            hits.append((hj, s, syms))
            s -= post
            j = hj + 1
        raise VerifyError("Too many hits")


def verify_right_parity(rp: Dict[str, Any], expected_is_odd: bool) -> Tuple[int, int]:
    is_odd = rp["is_odd"]
    require(is_odd is expected_is_odd, "Parity flag mismatch")
    m0 = rp["m0"]
    k0 = rp["k0"]
    require(isinstance(m0, int) and m0 >= 2 and k0 == 2 * m0 + (1 if is_odd else 0), "Invalid m0/k0")
    schema = rp["schema"]
    require(schema[0][0] == 0 and schema[0][1] == 0 and schema[0][4][0] == 4, "R_0 must start at 4")
    exp_end_d1 = 10 if is_odd else 1
    require(schema[-1][2] == 18 and schema[-1][3] == exp_end_d1, "R schema must end at a = 9k + 1")
    require(schema[-1][4][2] == -1 and schema[-1][4][3] == -1, "R_{36k+6} and R_{36k+7} must equal -1")
    for i in range(len(schema) - 1):
        c0, d0, c1, d1, blk = schema[i]
        nc0, nd0, _, _, _ = schema[i + 1]
        require(len(blk) == 4 and (c1 - c0) >= 0 and (c1 - c0) * m0 + (d1 - d0) >= 0, f"Bad seg {i}")
        require(c1 == nc0 and d1 + 1 == nd0, f"Schema gap between seg {i} and seg {i+1}")

    k_aff = Aff(2, 0, k0)
    expected_tasks = []
    for idx, (c0, d0, c1, d1, blk) in enumerate(schema):
        V1 = c1 - c0
        V0 = (c1 - c0) * m0 + (d1 - d0)
        a_lo = Aff(c0, 0, c0 * m0 + d0)
        next_blk0 = schema[idx + 1][4][0] if idx + 1 < len(schema) else None
        for r in range(4):
            s_in = blk[r]
            if r < 3:
                expected_tasks.append((idx, r, "all", s_in, blk[r + 1], Dom(V1, V0, k_aff, a_lo + Aff(0, 1, 0))))
            else:
                if idx == len(schema) - 1:
                    if V1 > 0 or V0 > 0:
                        expected_tasks.append((idx, 3, "int", s_in, blk[0], Dom(V1, V0 - 1, k_aff, a_lo + Aff(0, 1, 0))))
                elif next_blk0 == blk[0]:
                    expected_tasks.append((idx, 3, "all", s_in, blk[0], Dom(V1, V0, k_aff, a_lo + Aff(0, 1, 0))))
                else:
                    if V1 > 0 or V0 > 0:
                        expected_tasks.append((idx, 3, "int", s_in, blk[0], Dom(V1, V0 - 1, k_aff, a_lo + Aff(0, 1, 0))))
                    expected_tasks.append((idx, 3, "end", s_in, next_blk0, Dom(0, 0, k_aff, Aff(c1, 0, c1 * m0 + d1))))

    rtrees = rp["right_trees"]
    require(len(rtrees) == len(expected_tasks), "right_trees count mismatch")
    leaves = 0
    for (idx, r, part, s_in, s_exp, dom), got in zip(expected_tasks, rtrees):
        require(got["idx"] == idx and got["r"] == r and got["part"] == part, "Task key mismatch")
        require(got["s_in"] == s_in and got["s_exp"] == s_exp, "Task offset mismatch")

        def check_r_leaf(d: Dom, _ld, _r=r, _sin=s_in, _sexp=s_exp):
            out, _ = StrictSymW(d).W_sym_with_hits(_r, _sin)
            require(out == _sexp, f"Right leaf mismatch: got {out}, exp {_sexp}")

        leaves += verify_partition_tree(dom, got["tree"], check_r_leaf)

    # Verify group 36k+6 sharpness: L(-2) has 0 hits, R(-1) has 1 hit at j = 3k by [1]!
    dom_last = Dom(0, 0, k_aff, 9 * k_aff + 1)

    def check_sharp_L(d: Dom, ld):
        out, hits = StrictSymW(d).W_sym_with_hits(2, -2)
        require(out == -1 and len(hits) == 0, "Sharpness L(-2) must have 0 hits and output -1")
        require(isinstance(ld, dict) and ld.get("hits") == 0 and ld.get("o") == -1, "Bad sharp_L leaf metadata")

    def check_sharp_R(d: Dom, ld):
        sw = StrictSymW(d)
        out, hits = sw.W_sym_with_hits(2, -1)
        require(out == -1 and len(hits) == 1, "Sharpness R(-1) must have exactly 1 hit and output -1")
        hj, s_at, syms = hits[0]
        require(d.eq0(hj - sw.d) and s_at == -1 and syms == [1], "Sharpness R(-1) hit must be [1] at j=3k")
        require(isinstance(ld, dict) and ld.get("syms") == [1] and ld.get("hit_j_eq_3k") is True,
                "Bad sharp_R leaf metadata")

    verify_partition_tree(dom_last, rp["sharp_L_tree"], check_sharp_L)
    verify_partition_tree(dom_last, rp["sharp_R_tree"], check_sharp_R)
    return k0, leaves


def sym2_int(q: int, m: int) -> int:
    qm = q % m
    return 1 + qm if qm < m - 1 else -1


def sym3_int(q: int, m: int, h: int) -> int:
    R = m * (h + 1)
    b, j = divmod(q % R, h + 1)
    if j == h:
        return -1
    return 1 + 2 * j + (1 if (b % 2 == 0 and 2 * j >= b) else 0)


def group4_hits_int(f: int, n: int):
    m = n + 1
    h = n // 2
    c = n // 3
    R = m * (h + 1)
    q0 = f * (c + 1)
    u = q0 % m
    b0, x0 = divmod(q0 % R, h + 1)
    b0_even = (b0 % 2 == 0)
    hits: Dict[int, List[int]] = {1: [], 2: [], 3: []}
    for v in (1, 2, 3):
        num = u + 1 - v
        if num >= 0 and num % 2 == 0:
            i = num // 2
            if i < c:
                hits[v].append(i)
        for d3 in (0, 1):
            if d3 == 1 and not b0_even:
                continue
            i = 1 + 2 * x0 + d3 - v
            if 0 <= i < c:
                J = x0 + i
                if J < h:
                    actual_d = 1 if (b0_even and 2 * J >= b0) else 0
                    if actual_d == d3 and i not in hits[v]:
                        hits[v].append(i)
        hits[v].sort()
    return hits


def sym4_int(q: int, n: int, cache: Dict[int, int]) -> int:
    c = n // 3
    f, i = divmod(q, c + 1)
    if i == c:
        return -1
    if f not in cache:
        chain = []
        cur = f
        while cur not in cache:
            gh = group4_hits_int(cur - 1, n)
            o1 = 2 if (gh[1] and gh[2] and gh[1][0] <= gh[2][-1]) else 1
            o2 = 2 if gh[2] else 1
            if o1 == o2:
                val = o1
                break
            chain.append(cur)
            cur -= 1
        else:
            val = cache[cur]
        cache[cur] = val
        for x in chain:
            cache[x] = val
    gh = group4_hits_int(f, n)
    v = cache[f]
    if v == 1:
        if gh[1] and gh[1][0] <= i:
            i1 = gh[1][0]
            v = 2
            for h2 in gh[2]:
                if i1 <= h2 <= i:
                    v = 3
                    break
    else:
        if gh[2] and gh[2][0] <= i:
            v = 3
    return 3 * i + v


def is_open4_int(t: int, n: int, cache: Dict[int, int]) -> bool:
    m = n + 1
    q, r = divmod(t, m)
    if r == 0:
        return False
    if r == sym2_int(q, m):
        return False
    if r == sym3_int(q, m, n // 2):
        return False
    if r == sym4_int(q, n, cache):
        return False
    return True


def verify_finite_sharp(rows: List[Dict[str, Any]], k0_even: int, k0_odd: int) -> List[int]:
    needed = sorted(
        k for k in range(3, max(k0_even, k0_odd))
        if (k % 2 == 0 and k < k0_even) or (k % 2 == 1 and k < k0_odd)
    )
    by_k = {r["k"]: r for r in rows}
    for k in needed:
        require(k in by_k, f"Missing finite sharp base case k={k}")
        row = by_k[k]
        n = 12 * k
        d = 3 * k
        E = n + 5
        G = 3 * n + 7
        N = d * G
        require(row["n"] == n and row["N"] == N, f"Header mismatch at k={k}")
        cache: Dict[int, int] = {}
        L_t, R_t = -1, 4
        L_prev, R_prev = 0, 0
        for step in range(1, N + 1):
            L_t -= E
            while not is_open4_int(L_t, n, cache):
                L_t -= 1
            R_t -= E
            while not is_open4_int(R_t, n, cache):
                R_t -= 1
            if step == N - 1:
                require(L_t < R_t, f"k={k} merged early before N-1")
                L_prev, R_prev = L_t, R_t
        require(L_t == R_t, f"k={k} failed to merge at N")
        require(L_prev == row["L_at_N_minus_1"] and R_prev == row["R_at_N_minus_1"] and L_t == row["merge_time"],
                f"k={k} finite receipt mismatch")
    return needed


def main() -> int:
    default_cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "right_path_cert.json")
    ap = argparse.ArgumentParser(description="Check the right path and the last group for first-merge optimality at depth n(3n+7)/4.")
    ap.add_argument("pos_cert", nargs="?", default=None, help="Optional positional certificate JSON path.")
    ap.add_argument("-c", "--cert", default=None, help="Certificate JSON path.")
    ap.add_argument("-q", "--quiet", action="store_true", help="Suppress pass output.")
    args = ap.parse_args()
    path = args.cert or args.pos_cert or default_cert
    try:
        with open(path, "r") as f:
            cert = json.load(f)
        require(cert.get("schema_version") == 1, "Bad schema_version")
        require(cert.get("problem") == "self-banning-rows-opening-run-departure-exact-merger-depth", "Wrong problem")
        k0_even, even_leaves = verify_right_parity(cert["right_path_even"], expected_is_odd=False)
        k0_odd, odd_leaves = verify_right_parity(cert["right_path_odd"], expected_is_odd=True)
        fin_ks = verify_finite_sharp(cert["finite_cases_right"], k0_even, k0_odd)
        if not args.quiet:
            print(
                f"VERIFIED PASS: right_even={even_leaves} leaves (k>={k0_even}), "
                f"right_odd={odd_leaves} leaves (k>={k0_odd}), "
                f"group_36k+6_sharpness=PASS, finite_sharp=k{fin_ks[0]}..{fin_ks[-1]}"
            )
        return 0
    except (VerifyError, KeyError, TypeError, ValueError, json.JSONDecodeError, OSError) as exc:
        print(f"VERIFICATION FAILED ({path}): {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
