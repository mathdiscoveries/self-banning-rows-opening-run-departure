# Exact Opening-Run Departure Index for Self-Banning Rows (OEIS A398589)

**Pod:** `self-banning-rows-opening-run-departure`  
**Authoring Role:** Lead Theorist (`pod-self-banning-rows-opening-run-depar-theorist`)  
**Status:** Complete unconditional proof for all $n \ge 3$ (plus pure periodicity at $n = 1, 2$, self-contained unconditional eventual periodicity, exact projected least periods $P_1, \dots, P_4$, and exact fifth-symbol extinction depth $n(3n+7)/4$ for all $n = 12k \ge 36$).

---

## 1. Problem Statement and Main Theorems

Fix an integer $n \ge 1$. Define **row $n$ of the self-banning triangle (OEIS A398589)**, denoted $a_n : \mathbb{N} \to \mathbb{N}$, recursively by:
- $a_n(0) = n$;
- for every $t \ge 1$, $a_n(t)$ is the least integer $v \ge n$ that does not appear among $a_n(\max(0, t-v)), \dots, a_n(t-1)$.

Equivalently, a value $v \ge n$ is **banned** at time $t$ iff there exists $s < t$ with $t \le s + v$ and $a_n(s) = v$: each occurrence of $v$ forbids $v$ for the next $v$ positions.

### Theorem 1 (Opening Run, Boundedness, and Unconditional Eventual Periodicity)
For every $n \ge 1$:
1. *(Opening run)* $a_n(s) = n + s$ for all $0 \le s \le n$.
2. *(Quadratic upper bound)* $a_n(t) \le (n+1)^2$ for all $t \ge 0$.
3. *(Eventual periodicity)* $a_n$ is eventually periodic: there exists a unique **least eventual period** $L(n) > 0$ such that $a_n(t + L(n)) = a_n(t)$ for all sufficiently large $t$, and $L(n)$ divides every eventual period of $a_n$.
4. *(Pure periodicity boundary)* Rows $n = 1$ (least period $L(1) = 4$, repeating `[1, 2, 1, 3]`) and $n = 2$ (least period $L(2) = 36$) are purely periodic ($T_0 = 0$).

For $n \ge 3$, call $Q \in \mathbb{N}$ an **aligned periodic multiple** of $a_n$ if $L(n) \mid Q$ and $a_n(t + L(n)) = a_n(t)$ for all $t \ge Q$. Define the **opening-run departure index**
$$s_0(n) := \min\{s \in \mathbb{N} : a_n(Q + s) \ne a_n(s)\}.$$

### Theorem 2 (Exact Departure Index Law for All $n \ge 3$)
For every integer $n \ge 3$, the departure index $s_0(n)$ is well-defined, independent of the choice of aligned periodic multiple $Q$, and equals:
$$s_0(n) = \begin{cases}
2 & \text{if } n \text{ is odd}, \\
3 & \text{if } n \text{ is even and } 3 \nmid n, \\
4 & \text{if } 6 \mid n \text{ and } n \ne 12, \\
5 & \text{if } n = 12.
\end{cases}$$
Equivalently, for every $n \ge 3$ with $n \ne 12$,
$$s_0(n) = \min(m(n), 4),$$
where $m(n) = \min\{d \ge 1 : d \nmid n\}$ is the least positive non-divisor of $n$ (OEIS A007978). In particular, no row $n \ge 3$ is purely periodic ($s_0(n) \le 5$).

### Theorem 3 (Exact Projected Least Periods)
Write $m = n + 1$, $h = n/2$ (for $2 \mid n$), and $c = n/3$ (for $3 \mid n$).
1. For every $n \ge 1$, the first symbol $n$ has exact occurrences $a_n(t) = n \iff m \mid t$ (least period $P_1 = m$), and the first two symbols $\{n, n+1\}$ are purely periodic from $t = 0$ with least joint period $P_2 = m^2$.
2. For every even $n \ge 2$, the first three symbols $\{n, n+1, n+2\}$ are purely periodic from $t = 0$ with least joint period $P_3 = m^2(h+1)$ and $n(n+1)/2$ uses of $n+2$ per period.
3. For every $n$ divisible by $6$, the first four symbols $\{n, n+1, n+2, n+3\}$ are purely periodic from $t = 0$ with least joint period $P_4 = m^2(h+1)(c+1)$ and $\binom{n+2}{3}$ uses of $n+3$ per period.

### Theorem 4 (Sharp Fifth-Symbol Extinction Depth for $12 \mid n$)
For every $n = 12k$ with $k \ge 3$ ($n \ge 36$), let $B$ be the inverse greedy threshold map of symbol $n+4$ (minimum gap $E = n+5$) over the proved $P_4$-periodic $4$-symbol lower word. Then the backward predecessor frontier $(B^j(-1), B^j(4)]$ of phase $4$ is nonempty for all $0 \le j < n(3n+7)/4$ and first becomes empty at exact generation
$$j^*(n) = \frac{n(3n+7)}{4} = 3k(36k + 7).$$
For the two small multiples of $12$: at $n = 24$ ($k = 2$), the frontier first empties at $j^*(24) = 468$; at $n = 12$ ($k = 1$), symbol $16$ returns to phase $4$ after $341$ forward uses at $t = 5919 = P_4(12) + 4$, while the $6$th-symbol ($17$) backward frontier $(B_6^j(-1), B_6^j(5)]$ empties at generation $5$ (at $t = -92$).

---

## 2. Foundational Lemmas (Self-Contained)

### Lemma 2.1 (Opening Run)
For $0 \le s \le n$, $a_n(s) = n + s$.

*Proof.* By strong induction on $s \le n$. For $0 \le r < s$, the inductive hypothesis gives $a_n(r) = n + r$, and since $s - r \le s \le n \le n + r$, every value $v \in \{n, \dots, n+s-1\}$ is banned at time $s$. Meanwhile $n + s$ has not occurred at any $r < s$, so $n + s$ is not banned at $s$. Hence $a_n(s) = n + s$. $\blacksquare$

### Lemma 2.2 (First Symbol Clock)
For every $n \ge 1$ and $t \ge 0$, $a_n(t) = n \iff (n+1) \mid t$.

*Proof.* By strong induction on $t$. Write $m = n + 1$. At $t = 0$, $a_n(0) = n$ and $m \mid 0$. For $t \ge 1$, if $m \mid t$ then the last multiple of $m$ strictly before $t$ is $t - m$, which lies at distance $m = n + 1 > n$, so by the inductive hypothesis $n$ does not occur in $[t - n, t - 1]$; being the minimum allowed value, $a_n(t) = n$. If $m \nmid t$, write $t = qm + r$ with $1 \le r \le n$; then $s = qm < t$ has $a_n(s) = n$ and $t - s = r \le n$, so $n$ is banned at $t$ and $a_n(t) \ne n$. $\blacksquare$

### Lemma 2.3 (Quadratic Upper Bound & Unconditional Eventual Periodicity)
For every $n \ge 1$ and $t \ge 0$, $a_n(t) \le (n+1)^2$. Hence $a_n$ is eventually periodic.

*Proof.* Set $M = (n+1)^2$, and fix any $t \ge 0$. Consider the window $W = [\max(0, t - M), t - 1] \cap \mathbb{N}$.
- If $t \ge M$, then $|W| = M = (n+1)^2$ consists of $n+1$ consecutive blocks of length $n+1$, so $W$ contains exactly $n+1$ multiples of $n+1$, all holding value $n$ by Lemma 2.2. Thus at most $M - (n+1) = n^2 + n$ indices in $W$ hold values $> n$.
- If $t < M$, write $t = q(n+1) + r$ with $0 \le q \le n$ and $0 \le r \le n$. Then $W = [0, t-1]$ contains $\lceil t/(n+1) \rceil$ multiples of $n+1$: if $r = 0$, this count is $q$, leaving $qn \le n^2$ indices for values $> n$; if $r \ge 1$, this count is $q + 1$, leaving $qn + r - 1 \le n^2 + n - 1$ indices for values $> n$.

In both cases, $W$ contains at most $n^2 + n$ indices holding values strictly greater than $n$. On the other hand, if every $v \in \{n+1, n+2, \dots, M\}$ were banned at time $t$, each of these $M - n = n^2 + n + 1$ distinct values would have to appear in $[\max(0, t-v), t-1] \subseteq W$, forcing at least $n^2 + n + 1$ indices in $W$ to hold values $> n$, a contradiction. Therefore at least one $v \in \{n+1, \dots, M\}$ is unbanned at $t$, proving $a_n(t) \le M = (n+1)^2$.

Since every value $v$ ever occurring in $a_n$ satisfies $v \le M$, the value $a_n(t)$ for $t \ge M$ depends solely on the trailing $M$-tuple $(a_n(t-M), \dots, a_n(t-1)) \in \{n, \dots, M\}^M$. By the pigeonhole principle on this finite set, some state repeats at $t_1 < t_2$ ($M \le t_1 < t_2$), whence $a_n(t + (t_2 - t_1)) = a_n(t)$ for all $t \ge t_1$. $\blacksquare$

### Lemma 2.4 (Eventual Period Alignment and Projection)
1. Let $a : \mathbb{N} \to \mathbb{N}$ be eventually periodic and let $L > 0$ be its least eventual period. Then $L$ divides every eventual period $P > 0$ of $a$, and for any two aligned periodic multiples $Q_1, Q_2$ of $a$ and any $s \ge 0$, $a(Q_1 + s) = a(Q_2 + s)$.
2. *(Pure-to-aligned alignment)* If a function $f : \mathbb{N} \to \alpha$ is purely periodic with some period $P > 0$ ($f(t + P) = f(t)$ for all $t \ge 0$) and eventually periodic with period $L > 0$ from $Q$ ($f(t + L) = f(t)$ for all $t \ge Q$) with $L \mid Q$, then $f(Q + s) = f(s)$ for all $s \ge 0$.
3. *(Greedy layering)* For any $K \ge 1$, the projection $a_{n, <K}(t) := a_n(t)$ if $a_n(t) < n + K$ and $\bot$ otherwise depends solely on the greedy placement of symbols $n, n+1, \dots, n+K-1$ (larger values never affect when smaller values are banned or selected).
4. *(Galois adjunction for backward predecessors)* Fix a $P$-periodic lower word $w : \mathbb{Z} \to \{0, 1\}$ (where $0$ means open, $1$ means occupied by a smaller symbol) and minimum gap $E = v + 1$. On open times, define the forward greedy map $F(u) := \min\{x \text{ open} : x \ge u + E\}$ and the inverse threshold map $B(t) := \max\{x \text{ open} : x \le t - E\}$. Then for open $u, t$:
   $$F(u) \le t \iff u \le B(t).$$
   Consequently, if $t^*$ is open and $t^*_-$ is the largest open time strictly below $t^*$, then an open time $u$ satisfies $F^j(u) = t^*$ iff $u \in (B^j(t^*_-), B^j(t^*)]$. In particular, if $B^j(t^*_-) = B^j(t^*)$ for some $j \ge 1$, then $t^*$ has no $j$-th predecessor and therefore **cannot** occur at phase $t^* \pmod P$ on any eventual cycle of the greedy symbol $v$ over $w$.

*Proof.*
(1) If $L_1, L_2 > 0$ are eventual periods from $T_1, T_2$, set $d = \gcd(L_1, L_2)$ and choose $x, y \in \mathbb{N}$ with $x L_1 = y L_2 + d$. For any $t \ge \max(T_1, T_2)$, $a(t + d) = a(t + d + y L_2) = a(t + x L_1) = a(t)$, so $d$ is an eventual period. By minimality of $L$, $L = \gcd(L, P) \mid P$. For aligned multiples $Q_1 = q_1 L, Q_2 = q_2 L$, take $q = \max(q_1, q_2)$: $a(Q_1 + s) = a(qL + s) = a(Q_2 + s)$.
(2) Let $d = \gcd(P, L)$ and choose $x, y \in \mathbb{N}$ with $x L = y P + d$. Choose $k \in \mathbb{N}$ with $k P \ge Q$. For every $t \ge 0$,
$$f(t) = f(t + kP) = f(t + kP + xL) = f(t + (k + y)P + d) = f(t + d).$$
Since $d \mid L \mid Q$, $f(Q + s) = f(s)$ for all $s \ge 0$.
(3) Immediate by strong induction on $t$: whether $v \in \{n, \dots, n+K-1\}$ is banned at $t$ depends only on previous occurrences of $v$, and choosing $v$ requires only that all $w \in \{n, \dots, v-1\}$ be banned and $v$ not banned.
(4) Since $t$ is open, $F(u) \le t \iff u + E \le t$ (if $u + E \le t$, then $x = t$ is itself an open time $\ge u + E$, so $F(u) \le t$; conversely $u + E \le F(u) \le t$). Because $u$ is open and $B(t)$ is the greatest open integer $\le t - E$, this is equivalent to $u \le B(t)$. Hence $F(u) = t^* \iff F(u) \le t^* \land \neg(F(u) \le t^*_-) \iff B(t^*_-) < u \le B(t^*)$, and induction on $j$ yields $F^j(u) = t^* \iff B^j(t^*_-) < u \le B^j(t^*)$ since $B$ is monotone and preserves openness. $\blacksquare$

### Lemma 2.5 (Pure Periodicity of Rows $n = 1$ and $n = 2$)
- For $n = 1$: the 4-term word `[1, 2, 1, 3]` repeats purely with $L(1) = 4$ (at $t \ge 4$, the preceding 3 terms repeat the exact cooldowns of $t - 4$, verified directly on $t \in [0, 7]$; since $a_1(0) = 1, a_1(1) = 2, a_1(3) = 3$, no proper divisor of $4$ is a period).
- For $n = 2$: direct computation of $a_2(0 \dots 42)$ shows $a_2(t) \le 7$ for $t \in [0, 35]$ and $a_2(36 + r) = a_2(r)$ for $0 \le r \le 6$ (covering the maximum ban length $7$), so by induction $a_2(t + 36) = a_2(t)$ for all $t \ge 0$. Checking proper divisors $d \mid 36$ confirms $L(2) = 36$.

---

## 3. Clocks for Symbols 1–3 and Departure Off the Multiples of Six

Write $m = n + 1$ and decompose time as $t = qm + r$ with $q = \lfloor t/m \rfloor$ and $0 \le r < m$.

### Proposition 3.1 (Second Symbol Clock and Least Period $P_2 = m^2$)
For every $n \ge 1$ and $t = qm + r$ ($0 \le r < m$),
$$a_n(qm + r) = n + 1 \iff r \ne 0 \text{ and } r \equiv q + 1 \pmod m.$$
The first two symbols $\{n, n+1\}$ are purely periodic from $t = 0$ with least joint period $P_2 = m^2$.

*Proof.* Symbol $n+1$ starts at $t = 1 = 0 \cdot m + 1$ and has minimum gap $m + 1$. For $0 \le j \le m - 2$, $1 + j(m+1) = jm + (j+1)$ avoids $r = 0$, so each step takes exact gap $m + 1$. From $(m-2)m + (m-1) = m^2 - m - 1$, adding $m + 1$ proposes $m^2 \equiv 0 \pmod m$, which holds $n$; postponing by $1$ lands at $m^2 + 1$, repeating identically every $m^2$ steps. For minimality: $m \mid P_2$ by Lemma 2.2, and row $q$ omits $n+1$ iff $q \equiv m - 1 \pmod m$, forcing $m \mid (P_2 / m)$, so $P_2 = m^2$. $\blacksquare$

### Proposition 3.2 (Odd $n \ge 3 \implies s_0(n) = 2$)
For every odd $n \ge 3$, $s_0(n) = 2$.

*Proof.* By Lemma 2.4(2) and Proposition 3.1, $a_n(Q) = n$ and $a_n(Q+1) = n+1$ for every aligned multiple $Q$. Write $m = n + 1 = 2h$ with $h \ge 2$, and set $d_3 = m + 2$ (minimum gap for $n+2$). Relative to $Q$ (extended periodically backward over the $m^2$-periodic 2-symbol word): times $0, 1$ are blocked by $n, n+1$, while $-1 = (-1)m + (m-1)$ is open (since $q+1 \equiv 0 \ne m-1$). Of the three candidate predecessors $2 - d_3 = -m$, $1 - d_3 = -m-1 = (-2)m + (m-1)$, and $-d_3$, the first holds $n$ ($r=0$) and the second holds $n+1$ ($r = m-1 \equiv -2 + 1 \pmod m$). Hence $B_3(2) = -d_3$ and $B_3(-1) \le -d_3 - 1$, leaving $t_1 = -d_3$ as the unique possible predecessor of $2$.

For $1 \le j < h$, put $t_j = -j d_3 = (-j-1)m + (m - 2j)$. Its residue satisfies $2 \le m - 2j \le m - 2$, and its left neighbor $t_j - 1$ has residue $m - 2j - 1 \notin \{0, (-j-1)+1 \bmod m\}$ (since $m - 2j - 1 \equiv -j \pmod m \iff j + 1 \equiv 0 \pmod m$, impossible for $1 \le j < h$). Thus $t_j - 1$ is open, forcing $t_{j+1} = t_j - d_3$ as the sole possible predecessor of $t_j$. At $j = h$, $t_h = -h(2h+2) = -(h+1)m \equiv 0 \pmod m$ is occupied by $n$. Thus phase $2$ has no $h$-th predecessor, so $a_n(Q+2) \ne n+2$, proving $s_0(n) = 2$. $\blacksquare$

### Proposition 3.3 (Even $n \ge 2$: Third Symbol Clock and Least Period $P_3 = m^2(h+1)$)
Let $n = 2h$ ($h \ge 1$), $m = 2h + 1$. Then the first three symbols $\{n, n+1, n+2\}$ are purely periodic from $t = 0$ with least joint period $P_3 = m^2(h+1)$ and $h(2h+1) = n(n+1)/2$ uses of $n+2$ per period. Explicitly, for any $q \in \mathbb{Z}$, divide $q \bmod m(h+1)$ by $h+1$ to obtain quotient $b \in [0, m-1]$ and remainder $j \in [0, h]$:
- if $j = h$, symbol $n+2$ does not occur in row $q$;
- if $0 \le j < h$, symbol $n+2$ occurs in row $q$ at the unique residue
  $$r_3(q) = 1 + 2j + \mathbf{1}\{b \text{ is even and } 2j \ge b\}.$$
In particular, in the periodic backward extension from $t = 2$, the preceding $2h$ occurrences of $n+2$ are $-j(m+2)$ for $1 \le j \le h$ and $-j(m+2) - 1$ for $h < j \le 2h$.

*Proof.* Write grid coordinates $(q \bmod m, r)$. A free jump of $m+2$ maps $(q, r) \mapsto (q+1, r+2)$ (wrapping across $r = m-1$ as $(q, m-1) \mapsto (q+2, 1)$ and $(q, m-2) \mapsto (q+2, 0)$, the latter blocked by $n$ and skipping to $(q+2, 1)$ unless $(q+2, 1)$ is blocked by $n+1$, i.e. $q+2 \equiv 0 \pmod m$, where it skips to $(0, 2)$). Direct verification across the four trajectory stages gives:
1. *(Segment $b = 0$, starting at $(0, 2)$)*: $h$ uses at $(j, 2+2j)$ for $0 \le j < h$ (avoiding $r = 0$ and diagonal $r = q+1$ since $j+1 < 2j+2 < m$ for $j < h$), then wrap across $(h-1, 2h) \mapsto (h+1, 1)$ (skipping empty row $j = h$).
2. *(Odd segment $b = 2s+1$, starting at $(h+1+s, 1)$ for $0 \le s < h$)*: $h$ uses at $(h+1+s+j, 1+2j)$ for $0 \le j < h$ (diagonal collision would require $j \equiv h+s \pmod m$, impossible for $0 \le j < h$ since $h \le h+s \le 2h-1 < m$). The $h$-th step hits $(2h+1+s, 0) = (s, 0)$ and skips to $(s+1, 1)$ (since $1 \le s+1 \le h$, not $(0,1)$).
3. *(Even segment $b = 2s$, $1 \le s < h$, starting at $(s, 1)$)*: $s$ uses at $(s+j, 1+2j)$ for $0 \le j < s$ avoid the diagonal; at $j = s$, $(2s, 2s+1)$ collides with the diagonal $r = q+1$ and skips to $(2s, 2s+2)$; the remaining $h-s$ uses at $(s+j, 2+2j)$ for $s \le j < h$ avoid the diagonal ($j \equiv s-1$ out of range); the wrap hits $(s+h+1, 1)$.
4. *(Final even segment $b = 2h$, starting at $(h, 1)$)*: $h$ uses at $(h+j, 1+2j)$ for $0 \le j < h$ avoid the diagonal $r \equiv h+j+1 \pmod{2h+1}$ (since $1+2j \equiv h+j+1 \iff j \equiv h \pmod{2h+1}$, out of range for $0 \le j < h$). Notice here $2j \le 2h-2 < b = 2h$, so $\mathbf{1}\{b \text{ even} \land 2j \ge b\} = 0$ identically! The $h$-th step proposes $(2h+1, 0) \equiv (0, 0)$, skips $(0, 0)$ ($n$) and $(0, 1)$ ($n+1$), and lands back at $(0, 2)$.

Total rows advanced: $m$ segments of length $h+1$, so $m(h+1)$ rows = $P_3 = m^2(h+1)$ boxes, with $mh = n(n+1)/2$ uses. Since $P_2 = m^2 \mid P_3$ and empty rows for $n+2$ occur every $h+1$ rows, $P_3 / m^2$ is divisible by $h+1 / \gcd(m, h+1) = h+1$ (as $2(h+1) - m = 1$), so $P_3 = m^2(h+1)$ is the exact least period. Reading the last two segments ($b = 2h$ and $b = 2h-1$) backward from $(0, 2)$ gives exact negative-time positions $-j(m+2)$ ($1 \le j \le h$) and $-j(m+2) - 1$ ($h < j \le 2h$). $\blacksquare$

### Proposition 3.4 (Even $n \ge 4$ with $3 \nmid n \implies s_0(n) = 3$)
For every even $n \ge 4$ with $3 \nmid n$, $s_0(n) = 3$.

*Proof.* By Proposition 3.3 and Lemma 2.4(2), $a_n(Q + s) = n + s$ for $s \in \{0, 1, 2\}$. Set $D = m + 3$ (minimum gap for $n+3$). At phase $3$, times $0, 1, 2$ are occupied by $n, n+1, n+2$, and $-1$ is open (neither $r=0$, nor $r \equiv 0$, nor $r_3(-1)$ since row $-1$ has $j = h$, empty for $n+2$). The candidate predecessors $3-D = -m$, $2-D = -m-1$, $1-D = -m-2$ are occupied by $n, n+1, n+2$ respectively, leaving $u_1 = -D$ as the sole possible predecessor.

For $1 \le j \le h$, we check that $u_j - 1 = -jD - 1$ is open:
- $u_j - 1 \equiv -(3j+1) \pmod m$. Since $1 \le 3j+1 \le 3h+1 < 2m$, divisibility by $m$ requires $3j+1 = m = n+1 \iff 3j = n$, contradicting $3 \nmid n$.
- Set $c_j = \lceil(3j+1)/m\rceil \in \{1, 2\}$, so $u_j - 1 = (-j-c_j)m + (c_j m - 3j - 1)$. Collision with $n+1$ requires $c_j m - 3j - 1 \equiv -j - c_j + 1 \pmod m \iff 2j \equiv c_j - 2 \pmod m$. Since $1 \le 2j \le 2h = m-1$, $c_j = 2$ is impossible, and $c_j = 1$ forces $2j = m-1 = 2h \implies j = h$, where $3h + 1 > 2h + 1 = m$ so $c_h = 2$, contradiction.
- $u_j - 1$ lies $j + 1 \in [2, h+1] < m+2$ boxes before the $n+2$ occurrence $-j(m+2)$, so it cannot hold $n+2$.

Hence each $u_j$ ($1 \le j \le h$) has unique possible predecessor $u_{j+1} = -(j+1)D$.
- If $n \equiv 2 \pmod 6$, then $3 \mid m$ and $j_0 = m/3 \le h$ gives $u_{j_0} = -j_0(m+3) \equiv -3j_0 = -m \equiv 0 \pmod m$ (blocked by $n$).
- If $n \equiv 4 \pmod 6$, the chain reaches $j = h+1$, where $u_{h+1} = -(h+1)(2h+4) = (-h-3)m + (h-1)$, and $h - 1 \equiv (-h-3) + 1 \pmod{2h+1}$ (blocked by $n+1$).

In both cases phase $3$ has no predecessor chain, so $a_n(Q+3) \ne n+3$ and $s_0(n) = 3$. $\blacksquare$

---

## 4. Fourth-Symbol Recurrence and Exact Least Period $P_4$ for All $6 \mid n$ (Purely Algebraic Proof)

Let $n = 6k$ ($k \ge 1$), $m = 6k+1$, $h = 3k$, $c = 2k$, $R = m(h+1) = (6k+1)(3k+1)$, and $P^* = m^2(h+1)(c+1) = R m (c+1)$.

Partition rows into **groups** of $c+1 = 2k+1$ consecutive rows: group $g \ge 0$ starts at row $q = g(2k+1)$ and consists of rows $q + i$ ($0 \le i < 2k$) plus one empty separator row $q + 2k$. Within rows $0 \le i < 2k$, we place one scheduled fourth-symbol occurrence in residue $3i + v$ with $v \in \{1, 2, 3\}$. Notice $1 \le 3i + v \le 6k < m$, so Symbol $1$ ($r = 0$) never interferes.
- Within a group, stepping from $(i, 3i+v)$ to $(i+1, 3(i+1)+v')$ advances time by $m + 3 + (v' - v) \ge m + 3$ iff $v' \ge v$.
- Across a group boundary (skipping the empty separator row $q + 2k$), stepping from $(2k-1, 6k-3+v_{\text{last}})$ to $(2k+1, v_{\text{new}})$ advances time by $2m - (6k-3) + v_{\text{new}} - v_{\text{last}} = m + 4 + v_{\text{new}} - v_{\text{last}} \ge m + 3$ iff $v_{\text{new}} \ge v_{\text{last}} - 1$.

Say a **hit** occurs at $(i, v)$ in group starting at $q$ ($0 \le i < 2k$, $v \in \{1, 2, 3\}$) if either Symbol $2$ or Symbol $3$ occupies $(q + i, 3i + v)$. Define:
- `[12]` in $q$: $\exists\, 0 \le i_1 \le i_2 < 2k$ with hits at $(i_1, 1)$ and $(i_2, 2)$;
- `[23]` in $q$: $\exists\, 0 \le i_2 \le i_3 < 2k$ with hits at $(i_2, 2)$ and $(i_3, 3)$;
- `[123]` in $q$: $\exists\, 0 \le i_1 \le i_2 \le i_3 < 2k$ with hits at $(i_1, 1)$, $(i_2, 2)$, $(i_3, 3)$.

We replace the Round-1 computer-assisted case trees (2,178 integer branches / 86,400 Farkas branches) with a **9-line, zero-certificate, purely algebraic proof** (independently compiled in standalone zero-import pure-kernel Lean 4 in `TestFourth.lean`).

Set $u := q \bmod m \in [0, 6k]$ and $x := q \bmod (3k+1) \in [0, 3k]$.

### Lemma 4.1 (Symbol 2 Single-Group Rigidity)
If Symbol $2$ hits $(i, v)$ in group $q$ ($0 \le i < 2k$, $v \in \{1, 2, 3\}$), then $u + i < m$ (no wrap modulo $m$) and
$$2i + v = u + 1.$$

*Proof.* Since $u \le 6k$ and $i < 2k$, $u + i < 2m$. If $u + i \ge m$, then $(q + i) \bmod m = u + i - m \le i - 1$, giving Symbol $2$'s residue $1 + (u + i - m) \le i < 3i + v$, impossible. Hence $u + i < m$ and $1 + u + i = 3i + v \iff 2i + v = u + 1$. $\blacksquare$

**Immediate Corollaries of Lemma 4.1:**
- *(4.1a)* Symbol $2$ cannot hit both level $v$ and level $v+1$ in one group ($2i_1 + v = u + 1 = 2i_2 + v + 1$ has opposite parity).
- *(4.1b)* If Symbol $2$ hits levels $1$ and $3$ in one group, $2i_1 + 1 = 2i_3 + 3 \implies i_3 < i_1$.
- *(4.1c)* A Symbol $2$ hit at level $2$ forces $u = 2i + 1$ to be **odd** and $u \le 4k - 1$.
- *(4.1d)* A Symbol $2$ hit at level $3$ forces $u = 2i + 2 \ge 2$.
- *(4.1e — No consecutive Symbol 2 level-2 hits)* Symbol $2$ cannot hit level $2$ in both group $q$ and group $q + (2k+1)$: by (4.1c), $u$ is odd and $u \le 4k - 1$, so $u + (2k+1) \le 6k < m$; thus $(q + 2k + 1) \bmod m = u + 2k + 1$ is **even**, contradicting (4.1c) in group $q + 2k + 1$.

### Lemma 4.2 (Symbol 3 Single-Group Rigidity)
If Symbol $3$ hits $(i, v)$ in group $q$ ($0 \le i < 2k$, $v \in \{1, 2, 3\}$), then $x + i < 3k$ (no wrap modulo $3k+1$),
$$2x + 1 \le i + v \le 2x + 2,$$
and if $x = 0$ and $v = 2$, then $q \bmod m = 0$.

*Proof.* Since $(3k+1) \mid R$, $j := ((q+i)\bmod R) \bmod (3k+1) = (x+i) \bmod (3k+1)$, and $x + i < 2(3k+1)$. If $x + i \ge 3k+1$, then $j = x + i - (3k+1) \le i - 1$ (since $x \le 3k$), giving Symbol $3$'s residue $1 + 2j + \delta \le 2i < 3i + 1 \le 3i + v$, impossible. Hence $x + i < 3k+1$, so $j = x + i < 3k$ (by Symbol $3$ presence) and $3i + v = 1 + 2(x + i) + \delta$ with $\delta \in \{0, 1\}$, i.e. $2x + 1 \le i + v \le 2x + 2$. Finally, if $x = 0$ and $v = 2$, then $i + 2 \le 2 \implies i = 0$, so at row $q$ ($j = 0$) the equation $2 = 1 + 0 + \mathbf{1}\{b \text{ even} \land b \le 0\}$ forces $b = (q \bmod R)/(3k+1) = 0$. Since both $b = 0$ and $x = 0$, $q \bmod R = 0$, hence $q \bmod m = 0$ as $m \mid R$. $\blacksquare$

**Immediate Corollaries of Lemma 4.2:**
- *(4.2a)* Symbol $3$ cannot hit $(i_1, v)$ and $(i_2, v+1)$ with $i_1 \le i_2$: Lemma 4.2 gives $2x+1 \le i_1 + v$ and $i_2 + v + 1 \le 2x+2$, forcing $i_2 \le i_1$, hence $i_1 = i_2$, contradicting that Symbol $3$ occupies at most one residue per row.
- *(4.2b)* If Symbol $3$ hits levels $1$ and $3$ in one group, $i_1 \ge 2x > 2x - 1 \ge i_3$.
- *(4.2c)* Any Symbol $3$ hit at $v \in \{1, 2, 3\}$ forces $x \le k$: $3x + 1 \le x + i + v \le (3k - 1) + 3 = 3k + 2 \implies 3x \le 3k + 1 \implies x \le k$.
- *(4.2d)* A Symbol $3$ hit at level $3$ forces $x \ge 1$ (as $2x + 2 \ge i + 3 \ge 3$).

### Lemma 4.3 ($x$-Windows for `[12]` and `[23]`)
1. If `[12]` occurs in group $q$, then $0 \le x \le k$.
2. If `[23]` occurs in group $q$, then $1 \le x \le k$.

*Proof.*
(1) By (4.1a), the level-$1$ and level-$2$ hits cannot both be Symbol $2$, so at least one is Symbol $3$; apply (4.2c).
(2) By (4.1a) and (4.2a), the level-$2$ and level-$3$ hits ($i_2 \le i_3$) must be one Symbol $2$ and one Symbol $3$. If (S2 at $2$, S3 at $3$), (4.2c)–(4.2d) give $1 \le x \le k$. If (S3 at $2$, S2 at $3$), (4.2c) gives $x \le k$, and $x = 0$ would force $q \bmod m = 0$ by Lemma 4.2, contradicting (4.1d) ($u \ge 2$). $\blacksquare$

### Proposition 4.4 (Exclusion of All Three Obstruction Patterns)
For every $k \ge 1$ and every $q \in \mathbb{N}$:
1. **No Pattern 1 (`[123]`):** `[123]` never occurs in group $q$.
2. **No Pattern 2 (`[12];[23]`):** `[12]` in $q$ and `[23]` in $q + (2k+1)$ never both occur.
3. **No Pattern 3 (`[2];[2];[23]`):** `[2]` in $q$, `[2]` in $q + (2k+1)$, and `[23]` in $q + 2(2k+1)$ never all occur.

*Proof.*
1. Suppose hits occur at $(i_1, 1), (i_2, 2), (i_3, 3)$ with $i_1 \le i_2 \le i_3$. By (4.1a) and (4.2a), adjacent levels $(1, 2)$ and $(2, 3)$ must use distinct symbols. Since only Symbols $2$ and $3$ exist, levels $1$ and $3$ use the **same** symbol; whether both are S2 (4.1b) or both are S3 (4.2b), we obtain $i_3 < i_1$, contradiction.
2. Put $x_0 = q \bmod (3k+1)$ and $x_1 = (q + 2k + 1) \bmod (3k+1) = (x_0 + 2k + 1) \bmod (3k+1)$. By Lemma 4.3, $0 \le x_0 \le k$ and $1 \le x_1 \le k$. If $x_0 < k$, then $x_1 = x_0 + 2k + 1 \ge 2k + 1 > k$; if $x_0 = k$, then $x_1 = 0 < 1$; contradiction in both cases.
3. Put $x_r = (q + r(2k+1)) \bmod (3k+1)$ for $r \in \{0, 1, 2\}$. Since $2k + 1 \equiv -k \pmod{3k+1}$, stepping backward adds $k \pmod{3k+1}$. By Lemma 4.3, $x_2 \in [1, k]$, so $x_1 = x_2 + k \in [k+1, 2k]$ and $x_0 = x_2 + 2k \in [2k+1, 3k]$ (neither wraps). Since $x_0, x_1 > k$, (4.2c) forbids Symbol $3$ from hitting level $2$ in both groups $q$ and $q + (2k+1)$. Thus both level-$2$ hits are Symbol $2$, contradicting (4.1e). $\blacksquare$

### Theorem 4.5 (Fourth-Symbol Recurrence and Exact Least Period $P_4$)
For every $n = 6k$ ($k \ge 1$), the first four symbols $\{n, n+1, n+2, n+3\}$ are purely periodic from $t = 0$ with least joint period $P_4 = P^* = m^2(h+1)(c+1)$ and exactly $N = cR = \binom{n+2}{3}$ uses of $n+3$ per period. Moreover, in group $g \ge 0$ (starting at row $q = g(c+1)$), the $i$-th occurrence of $n+3$ ($0 \le i < c$) lies in row $q + i$ at exact residue $3i + v_g(i)$ where $v_g(i) \in \{1, 2, 3\}$ is produced by the uncapped greedy group schedule initialized at $p(0) = 1$, $p(g+1) = \max(1, v_g(c-1) - 1)$.

*Proof.* Define the uncapped schedule directly from $g = 0$: set $p(0) = 1$; in group $g$, sweep $i = 0, \dots, c-1$ starting from $v = p(g)$, incrementing $v$ whenever $(q+i, 3i+v)$ is hit by Symbol $2$ or $3$ (denote the resulting offset at row $i$ by $v_g(i)$); set $p(g+1) = \max(1, v_g(c-1) - 1)$.

We prove $p(g) \in \{1, 2\}$ and $v_g(c-1) \le 3$ for all $g \ge 0$ by strong induction on $g$:
- For $g = 0$, $p(0) = 1$; reaching $v_0(c-1) \ge 4$ requires `[123]` in group $0$, impossible by Proposition 4.4(1).
- For $g \ge 1$, the inductive hypothesis gives $v_{g-1}(c-1) \le 3$, so $p(g) = \max(1, v_{g-1}(c-1) - 1) \in \{1, 2\}$. If $p(g) = 1$, $v_g(c-1) \ge 4$ requires `[123]` in $g$, ruled out by Proposition 4.4(1). If $p(g) = 2$ and $v_g(c-1) \ge 4$, then `[23]` occurs in $g$ and $v_{g-1}(c-1) = 3$:
  - if $p(g-1) = 1$, then `[12]` occurs in $g-1$, contradicting Proposition 4.4(2);
  - if $p(g-1) = 2$, then `[2]` occurs in $g-1$; since $p(0) = 1$, necessarily $g \ge 2$ and $v_{g-2}(c-1) = 3$, forcing `[2]` in $g-2$ (whether $p(g-2)$ is $1$ or $2$), contradicting Proposition 4.4(3).

Thus the schedule stays strictly inside $\{3i+1, 3i+2, 3i+3\}$ for all $g \ge 0$, avoids all lower symbols, maintains all pairwise gaps $\ge m+3$, starts at $t_0^{\text{sched}} = 3$ (in group $0$, row $0$, residues $0, 1, 2$ hold $n, n+1, n+2$, so $v_0(0) = 3$), and at group $R$ (since $P_3 = mR$ divides $P^* = mR(c+1)$) also lands at $t_N^{\text{sched}} = P^* + 3$ (with $N = cR$).

Now squeeze the true greedy $n+3$ sequence $(g_r)_{r \ge 0}$ (with $g_0 = 3$):
- *Upper bound:* By induction on $r$, $g_r \le t_r^{\text{sched}}$ (since $t_r^{\text{sched}}$ is open and satisfies $t_r^{\text{sched}} \ge t_{r-1}^{\text{sched}} + m+3 \ge g_{r-1} + m+3$). In particular, $g_N \le P^* + 3$.
- *Lower bound:* Compare $(g_r)$ to the relaxed greedy schedule $(l_r)$ that respects ONLY Symbol $1$ ($r = 0$) and starts at $l_0 = 1$: in group $g$, $l_{gc+i} = (g(c+1)+i)m + (3i+1)$ for $0 \le i < c$ (interior gaps $m+3$; across each group boundary, $(c-1, 6k-2) + (m+3)$ proposes $(c+1, 0)$, postponing by $1$ to $(c+1, 1)$). By induction on $r$, $l_r \le g_r$, so $g_N \ge l_N = P^* + 1$.

Since $P^* + 1$ and $P^* + 2$ are occupied by $n+1$ and $n+2$ (as $P_3 \mid P^*$), we obtain $g_N = P^* + 3$ identically. Moreover, strong induction on $r$ shows $g_r = t_r^{\text{sched}}$ for every $r \ge 0$: in each group $g$ and row $i$, the relaxed lower bound $l_{gc+i} = (g(c+1)+i)m + (3i+1)$ rules out any earlier row or any residue $< 3i+1$, while the schedule chooses the smallest unblocked residue $\ge \max(3i+1, 3i + v_{\text{prev}})$ and therefore matches the greedy rule step by step. Consequently the 4-symbol word repeats purely from $t = 0$ with period $P^*$.

Finally, $N = c m (h+1) = 2k(6k+1)(3k+1) = \binom{6k+2}{3} = \binom{n+2}{3}$. Any joint period $P$ of the first four symbols must be a multiple of $P_3 = m^2(h+1)$ and divide $P^* = P_3(c+1)$, so $P^* / P = z$ divides both $c+1 = 2k+1$ and $N = 2k(6k+1)(3k+1)$. Since $\gcd(2k+1, 2k) = 1$, $\gcd(2k+1, 6k+1) = \gcd(2k+1, 2) = 1$, and $\gcd(2k+1, 3k+1) = \gcd(2k+1, k) = 1$, we have $\gcd(c+1, N) = 1$, forcing $z = 1$ and least period $P_4 = P^*$. $\blacksquare$

---

## 5. Fifth-Symbol Exclusion for $n \equiv 6 \pmod{12}$

### Proposition 5.1 ($n \equiv 6 \pmod{12} \implies s_0(n) = 4$)
For every $n = 6k$ with $k \ge 1$ odd, $s_0(n) = 4$.

*Proof.* By Theorem 4.5 and Lemma 2.4(2), $a_n(Q + s) = n + s$ for $s \in \{0, 1, 2, 3\}$. Put $h = 3k$, $m = 6k + 1 = 2h + 1$, $D = m + 3$, $E = m + 4$. Note that since $k$ is odd, $m \equiv 3 \pmod 4$ and $m \equiv 1 \pmod 3$. Work in the $P_4$-periodic backward extension from $t = 0$.

1. **Locating the preceding fourth-symbol occurrences:** Times $0, 1, 2$ are occupied by $n, n+1, n+2$, and $-1$ is free of them; the three candidates $3-D, 2-D, 1-D$ equal $-m, -m-1, -m-2$ (occupied by $n, n+1, n+2$), so the unique fourth-symbol predecessor of $3$ is $w_1 = -D$. Write the $j$-th preceding fourth-symbol occurrence as $w_j - e_j$ where $w_j = -jD$.
   Note that at any time $-j(m+a) - b$ with $c = \lceil(aj+b)/m\rceil$, Symbol $1$ occurs iff $m \mid (aj+b)$ and Symbol $2$ occurs iff $(a-1)j + b \equiv c - 1 \pmod m$. Moreover, any box $w_j - b$ ($1 \le b \le 3$, $1 \le j \le h$) lies $j + b < m + 2$ boxes before the known Symbol $3$ occurrence $-j(m+2)$, hence is free of Symbol $3$.
   - For $1 \le j < 2k$: $3j+1 < m$ and $2j+1 \in (0, m)$ (with $c = 1$), so $w_j - 1$ is open $\implies e_j = 0$ for $1 \le j \le 2k$.
   - At $j = 2k$: $3j+2 = m+1$ ($c = 2$), $2j+2 = 4k+2 \not\equiv 1 \pmod{6k+1}$, so $w_{2k} - 2$ is open $\implies e_{2k+1} \le 1$.
   - For $2k < j < h$: for $b \in \{1, 2\}$, $m < 3j+b < 2m$ ($c = 2$) and $1 < 2j+b < m$, so both $w_j - 1$ and $w_j - 2$ are open $\implies e_j \le 1$ for $2k < j \le h$.
   - At $j = h$: $3h+3 = 9k+3 \in (m, 2m)$ ($c = 2$) and $2h+3 = m+2 \equiv 2 \not\equiv 1 \pmod m$, so $w_h - 3$ is open $\implies e_{h+1} \le 2$.

2. **Unique fifth-symbol backward chain:** Put $u_j = -jE$. At phase $4$, times $0, 1, 2, 3$ are occupied by the first four symbols and $-1$ is open (not $r=0$, not $r \equiv 0$, row $-1$ is empty for both Symbol $3$ and Symbol $4$ since $-1 \equiv h \pmod{h+1}$ and $-1 \equiv c \pmod{c+1}$!). The candidates $4-E, 3-E, 2-E, 1-E$ are $-m, -m-1, -m-2, -m-3$ (occupied by Symbols $1, 2, 3, 4$), leaving $u_1 = -E$ uniquely.
   - For $1 \le j \le h$ and $b \in \{0, 1\}$, $u_j - b$ is open:
     - *S1:* $0 < 4j+b \le 4h+1 < 2m$, and $4j+b = m$ is impossible because $m \equiv 3 \pmod 4$.
     - *S2:* $3j+b \equiv c-1 \pmod m$ with $c \in \{1, 2\}$ and $0 < 3j+b < 2m$. Since $m \equiv 1 \pmod 3$, the only solution with $1 \le j \le h$ is $3j = m-1$ ($j = 2k$), $b = 1$, $c = 1$; there $4j+1 = 8k+1 > m$, giving $c = 2$ instead.
     - *S3:* $u_j - b$ is $2j + b \in [2, m]$ boxes before $-j(m+2)$, strictly within gap $m+2$.
     - *S4:* $u_j - b$ is $j + b - e_j \in [1, h+1] < D$ boxes before $w_j - e_j$ (since $e_j \le 1$ and $e_1 = 0$), strictly within gap $D$.
   - At $j = h+1$, $u_{h+1} = -(h+1)(2h+5) = (-h-4)m + (m-2)$ and $u_{h+1} - 1$ have residues $m-2, m-3$ in row $-h-4$ (neither $0$ nor $(-h-4)+1 \bmod m = h-2$). Both lie $1, 2$ boxes after the Symbol $3$ occurrence $-(h+2)(m+2)-1 = u_{h+1}-2$, so neither holds Symbol $3$, and their distance to $w_{h+1} - e_{h+1}$ is $h+1+b - e_{h+1} \in [h-1, h+2] \subset (0, D)$.
   - Hence the unique backward chain is $u_1, \dots, u_{h+1}$, whose forced next predecessor $u_{h+2} = -(h+2)(2h+5) = -(h+3)(2h+3) - 1$ is **occupied by Symbol $3$** (since $h+3 \le 2h$, as $h = 3k \ge 3$).

Thus phase $4$ has no $(h+2)$-th predecessor, proving $a_n(Q+4) \ne n+4$ and $s_0(n) = 4$. $\blacksquare$

---

## 6. Fifth-Symbol Exclusion and Sharp Extinction Depth for All $n = 12k$ ($k \ge 3$)

This section resolves the single remaining infinite class $n = 12k$ ($k \ge 3$), proving unconditionally both $s_0(12k) = 4$ and the sharp earliest-extinction depth $n(3n+7)/4$.

Set $n = 12k$, $m = 12k+1$, $h = 6k$, $c = 4k$, $d = 3k$, $R = m(h+1)$, $E = m+4$, and $G = 3n + 7 = 36k + 7$.

### 6.1 Group Transfer and Exact Quadratic-to-Linear Mod/Div Reduction

Index fifth-symbol groups by $g \ge 0$, where group $g$ starts at time $-gm(d+1)$ (row $Q_g = -g(d+1)$). Define the **group transfer** $W_g : \mathbb{Z} \to \mathbb{Z}$ by
$$B^d(-gm(d+1) + s) = -(g+1)m(d+1) + W_g(s).$$
Since $B$ is monotone, each $W_g$ is monotone nondecreasing. Starting from the initial open endpoints $L_0 = -1$ and $R_0 = 4$ (at $g = 0$: $-1$ is open as row $-1$ is empty for Symbols $3, 4$, and $4$ is open because row $0$ has Symbols $1, 2, 3, 4$ at $0, 1, 2, 3$), the endpoint trajectories evolve by
$$L_{g+1} = W_g(L_g), \qquad R_{g+1} = W_g(R_g).$$
Within group $g$, unblocked steps $j = 1, \dots, d$ visit unnormalized position $\mathrm{pos} = \mathrm{off} - 4j$ relative to row $Q_g - j$ (i.e. row $Q_g - j + \lfloor \mathrm{pos}/m \rfloor$, residue $\mathrm{pos} \bmod m$). Each time $\mathrm{pos}$ lands on a block of $\ell$ consecutive occupied lower boxes, $\mathrm{off}$ decreases by $\ell$. After step $j = d = 3k$, since $-(d+1)m = -dm - 4d - 1$, the output offset relative to group $g+1$ is
$$W_g(\mathrm{off}_0) = \mathrm{off}_{\text{final}} + 1 = \mathrm{off}_0 + 1 - (\text{total blocked boxes skipped in group } g).$$

**Upper Envelope Bound ($R_g \le 4$ for all $g \ge 0$):** Comparing $B$ with the relaxed threshold map keeping ONLY Symbol $1$ ($r = 0$): starting from $\mathrm{off} = 4$, step $j = 1$ lands on $\mathrm{pos} = 0$ (Symbol $1$) and drops to $\mathrm{off} = 3$; for $2 \le j \le d$, $\mathrm{pos} = 3 - 4j \equiv 3 - 4j \not\equiv 0 \pmod m$ (since $4j - 3 \in [5, 12k-3] \subset (0, m)$), so no further Symbol $1$ hits occur and the relaxed output is $3 + 1 = 4$. Hence $W_g(4) \le 4$ for all $g \ge 0$, and by monotonicity $R_g \le 4$ for all $g \ge 0$.

**Exact Quadratic-to-Linear Identity:** Write $g = 4t + r$ with $r \in \{0, 1, 2, 3\}$ and $0 \le t \le 9k + 1$. Because
$$4(3k+1) = 12k + 4 = m + 3 = 2(h+1) + 2 = 3(c+1) + 1,$$
although $Q_g = -(4t+r)(3k+1)$ is quadratic in $(k, t)$, its residues and quotients modulo every clock modulus are **purely linear** in $(k, t)$:
$$\begin{aligned}
Q_g \bmod m &= (-3t - r(3k+1)) \bmod m, \\
Q_g \bmod (h+1) &= (-2t - r(3k+1)) \bmod (h+1), \\
\lfloor Q_g / (h+1) \rfloor &= -2t + \lfloor (-2t - r(3k+1)) / (h+1) \rfloor, \\
Q_g \bmod (c+1) &= (-t - r(3k+1)) \bmod (c+1), \\
-\lfloor Q_g / (c+1) \rfloor &= 3t - \lfloor (-t - r(3k+1)) / (c+1) \rfloor.
\end{aligned}$$
Moreover, for all $0 \le g \le 36k + 6$ and $1 \le j \le 3k$, every row $q$ visited during $W_g$ satisfies
$$-(30k)(4k+1) = -120k^2 - 30k < -(36k+7)(3k+1) - 2 \le q < 0$$
for every $k \ge 3$ (since $12k^2 - 27k - 9 = 3(4k^2 - 9k - 3) \ge 18 > 0$ at $k \ge 3$). Thus every fourth-symbol query lies inside the negative corridor $q = -s(c+1) + i$ with $1 \le s \le 30k$ and $0 \le i \le 4k$.

### 6.2 Theorem 6.1 (16-Regime Closed-Form Fourth-Symbol Negative Corridor, All $k \ge 3$)

For every $k \ge 3$, every $1 \le s \le 30k$, and every $0 \le i < 4k$, write $s = 3p + \rho$ with $\rho \in \{0, 1, 2\}$. For any group $g$ and starting value $v_0 \in \{1, 2\}$, define the clamped carry $\mathrm{carry}(g, v_0) := 1$ if $v_g(c - 1; v_0) \le 2$ and $\mathrm{carry}(g, v_0) := 2$ if $v_g(c - 1; v_0) \ge 3$; on every reachable trajectory state (where $v_g(c-1) \le 3$ by Theorem 4.5) and at the anchor $s = 30k$ (where uncapped $v_{R-30k}(c-1; v_0) \le 2$ for both $v_0 \in \{1, 2\}$), $\mathrm{carry}(g, v_0)$ coincides identically with Theorem 4.5's uncapped $\max(1, v_g(c-1; v_0) - 1)$ (while on five rows where only $v_0 = 1$ is reachable, the unreachable input $v_0 = 2$ briefly hits a `[23]` slot reaching uncapped $v = 4$). In the $P_4$-periodic backward extension of Theorem 4.5, the fourth-symbol residue in row $q = -s(4k+1) + i$ is $3i + v(k, s, i)$ (and absent at $i = 4k$), where the incoming group offset $\mathrm{pre}(R - s) \in \{1, 2\}$ and exact offset $v(k, s, i) \in \{1, 2, 3\}$ are given uniformly for all $k \ge 3$ (with **no parity split on $k$**) by:

| $\rho$ | Range of $p$ | $\mathrm{pre}(R-s)$ | $\mathrm{carry}(R-s)$ on $(1, 2)$ | Exact offset $v(k, 3p+\rho, i)$ for $0 \le i < 4k$ |
|---:|---|---:|---|---|
| $0$ | $1 \le p \le 2k$ | $1$ | $(1, 1)$ | $1$ |
| $0$ | $2k+1 \le p \le 4k+1$ | $1$ | $(1, 2)$ | $1$ |
| $0$ | $4k+2 \le p \le 6k$ | $1$ | $(1, 2)$ | $1$ if $i < 12k+3-2p$, else $2$ |
| $0$ | $p = 6k+1$ | $1$ | $(1, 1)$ | $2$ (S3 hit at $i = 0$) |
| $0$ | $6k+2 \le p \le 8k+1$ | $2$ | $(1, 1)$ | $2$ |
| $0$ | $8k+2 \le p \le 10k$ | $1$ | $(1, 1)$ | $1$ if $i < 12k+1-p$, else $2$ |
| $1$ | $p = 0$ | $1$ | $(1, 2)$ | $1$ |
| $1$ | $1 \le p \le 2k-1$ | $1$ | $(1, 2)$ | $1$ if $i < 4k-2p$, else $2$ |
| $1$ | $p = 2k$ | $1$ | $(1, 1)$ | $2$ (S3 hit at $i = 0$) |
| $1$ | $2k+1 \le p \le 4k$ | $1$ | $(1, 1)$ | $1$ if $i < 4k-p$, else $2$ |
| $1$ | $4k+1 \le p \le 6k$ | $1$ | $(1, 1)$ | $1$ |
| $1$ | $p = 6k+1$ | $1$ | $(1, 2)$ | $1$ |
| $1$ | $6k+2 \le p \le 8k+1$ | $1$ | $(2, 2)$ | $1$ ($i < 16k+2-2p$), $2$ ($16k+2-2p \le i < 10k-p$), $3$ ($i \ge 10k-p$) |
| $1$ | $8k+2 \le p \le 10k-1$ | $1$ | $(1, 2)$ | $1$ |
| $2$ | $0 \le p \le 2k$ | $1$ | $(1, 2)$ | $1$ |
| $2$ | $2k+1 \le p \le 4k-1$ | $1$ | $(1, 2)$ | $1$ if $i < 8k-2p$, else $2$ |
| $2$ | $p = 4k$ | $1$ | $(1, 1)$ | $2$ (S3 hit at $i = 0$) |
| $2$ | $4k+1 \le p \le 8k$ | $1$ | $(1, 1)$ | $1$ if $i < 8k-p$, else $2$ |
| $2$ | $p = 8k+1$ | $1$ | $(1, 2)$ | $1$ |
| $2$ | $8k+2 \le p \le 10k-1$ | $1$ | $(1, 2)$ | $1$ if $i < 20k+2-2p$, else $2$ |

*Proof.* Because $R = m(h+1)$ is a period of Symbols $2$ and $3$, the residues of group $g_4 = R - s$ at row $q_0 = (R - s)(4k+1)$ equal the exact mathematical floor/mod of $q_{\text{neg}} = -s(4k+1) = -(3p+\rho)(4k+1)$:
$$u = (-2p - \rho(4k+1)) \bmod m, \quad x = (-p - \rho(4k+1)) \bmod (h+1), \quad b = \left(-2p + \left\lfloor \frac{-p - \rho(4k+1)}{h+1} \right\rfloor\right) \bmod m.$$
By Lemmas 4.1 and 4.2, in any group $g_4$, Symbol $2$ hits level $v$ iff $u + 1 - v$ is even and $i = (u+1-v)/2 \in [0, 4k-1]$, and Symbol $3$ hits level $v$ iff $i = 1 + 2x + \delta - v \in [0, 4k-1]$ with $x + i < 6k$ and $\delta = \mathbf{1}\{b \text{ even} \land 2(x+i) \ge b\}$.

Direct piecewise-linear evaluation across the $27$ contiguous $(k, p)$ sub-intervals (certified symbolically for all $k \ge 3$ in `prove_corridor_16.py` over $29$ exact 2D polyhedral leaves, and independently certified in builder's `departure_cert.json` Component B in $32$ zero-shift leaves) verifies every row of the table's exact hit set and carry pair $(\mathrm{carry}(R-s, 1), \mathrm{carry}(R-s, 2))$.

Crucially, at $s = 30k$ ($\rho = 0, p = 10k$), $\mathrm{carry}(R - 30k, 1) = \mathrm{carry}(R - 30k, 2) = 1$. Since by Theorem 4.5 $\mathrm{pre}(R - 30k) \in \{1, 2\}$, this **anchors** $\mathrm{pre}(R - (30k-1)) = 1$ unconditionally, with zero dependence on earlier groups. Propagating forward in group index ($s$ decreasing from $30k-1$ down to $1$):
- Every $\rho = 2$ group has $\mathrm{carry}(\cdot, 1) = 1$, feeding $\mathrm{pre} = 1$ into $\rho = 1$ (same $p$).
- Every $\rho = 1$ group has $\mathrm{carry}(\cdot, 1) = 2$ on $6k+2 \le p \le 8k+1$ (the unique $(2, 2)$ carry band) and $1$ elsewhere, feeding $\mathrm{pre}(R - 3p) = 2$ on $6k+2 \le p \le 8k+1$ and $1$ elsewhere.
- Every $\rho = 0$ group satisfies $\mathrm{carry}(R - 3p, \mathrm{pre}(R - 3p)) = 1$ (on $6k+2 \le p \le 8k+1$, $\mathrm{carry} = (1, 1)$ resets $\mathrm{pre} = 2$ back to $1$!), feeding $\mathrm{pre} = 1$ into $\rho = 2$ ($p - 1$).

Applying the proved jump thresholds from $\mathrm{pre}(R - s)$ yields the closed-form column $v(k, s, i)$ for every $k \ge 3$, $1 \le s \le 30k$, and $0 \le i < 4k$. $\blacksquare$

### 6.3 Theorem 6.2 (Exact 34/35-Regime Left Path $L_g$ and Terminal 4-Group Merger for All $k \ge 3$)

Write $k = 2m$ (even) or $k = 2m + 1$ (odd). For every $m \ge 3$ ($k \ge 6$), the exact left trajectory $(L_{4t}, L_{4t+1}, L_{4t+2}, L_{4t+3})$ for $0 \le t \le 9k+1$ (covering all $0 \le g \le 36k+6$, with final triple $(L_{36k+4}, L_{36k+5}, L_{36k+6})$ and terminal value $L_{36k+7} = -1$) takes values strictly in $\{-3, -2, -1\}$, partitions into **34** (even $k$) or **35** (odd $k$) exact hit-signature regimes with affine boundaries in $m$, and every single hit position $j(m, t)$ is an exact integer linear function of $(m, t)$ with $t$-slope $0, 1, 2, 3$ for Symbols $1, 2, 3, 4$ respectively:

#### Table A — Even $k = 2m$ ($m \ge 3$, i.e. $n = 24m \ge 72$): 34 Exact Regimes of $L_g$
Notation: each entry lists `r: off_in -> off_out [hits@j]`, where `j` is the exact linear hit step in $[1, 6m]$.

| # | $t$ range | $r = 0$ | $r = 1$ | $r = 2$ | $r = 3$ |
|---:|---|---|---|---|---|
| 0 | $0$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(2)@2m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` |
| 1 | $1$ | $-1{\to}-2$ `(4,3)@1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` |
| 2 | $2 \dots 2m$ | $-1{\to}-1$ `(4)@3t-1` | $-1{\to}-1$ `(2)@2m+t` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` |
| 3 | $2m+1 \dots 3m-1$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(4)@3t-6m-1` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` |
| 4 | $3m$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(4)@3m-1` | $-1{\to}-2$ `(1,3)@6m` | $-2{\to}-2$ `(2)@m` |
| 5 | $3m+1 \dots 4m-1$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@3t-6m-1` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(3)@2t-6m, (2)@t-2m` |
| 6 | $4m$ | $-2{\to}-1$ `()` | $-1{\to}-2$ `(4)@6m-1, (2)@6m` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(3,2)@2m` |
| 7 | $4m+1$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(2,4)@1` | $-2{\to}-2$ `(2)@2m+1` |
| 8 | $4m+2 \dots 6m-1$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(2)@t-4m, (4)@3t-12m-2` | $-2{\to}-2$ `(2)@t-2m` |
| 9 | $6m$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(2)@2m, (4)@6m-2` | $-2{\to}-3$ `(2)@4m, (3)@6m` |
| 10 | $6m+1$ | $-3{\to}-2$ `()` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@1` | $-1{\to}-2$ `(4)@1, (2)@4m+1` |
| 11 | $6m+2 \dots 8m-1$ | $-2{\to}-2$ `(3)@2t-12m-2` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@2t-12m-1` | $-1{\to}-2$ `(4)@3t-18m-2, (2)@t-2m` |
| 12 | $8m$ | $-2{\to}-2$ `(3)@4m-2` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@4m-1` | $-1{\to}-1$ `(4)@6m-1` |
| 13 | $8m+1$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(2,3)@4m+1` | $-2{\to}-1$ `()` |
| 14 | $8m+2$ | $-1{\to}-2$ `(4,2)@1` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(2)@4m+2, (3)@4m+3` | $-2{\to}-1$ `()` |
| 15 | $8m+3 \dots 9m$ | $-1{\to}-2$ `(4)@3t-24m-4, (3)@2t-12m-2` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(2)@t-4m, (3)@2t-12m-1` | $-2{\to}-1$ `()` |
| 16 | $9m+1$ | $-1{\to}-2$ `(4)@3m-1, (3)@6m` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(2)@5m+1` | $-1{\to}-1$ `(1)@6m` |
| 17 | $9m+2 \dots 10m-1$ | $-1{\to}-1$ `(4)@3t-24m-4` | $-1{\to}-1$ `(3)@2t-18m-2` | $-1{\to}-1$ `(2)@t-4m` | $-1{\to}-1$ `(1)@6m` |
| 18 | $10m$ | $-1{\to}-1$ `(4)@6m-4` | $-1{\to}-1$ `(3)@2m-2` | $-1{\to}-2$ `(1,2)@6m` | $-2{\to}-2$ `(3)@2m-1` |
| 19 | $10m+1 \dots 10m+2$ | $-2{\to}-3$ `(2)@t-8m-1, (4)@3t-24m-6` | $-3{\to}-3$ `(3)@2t-18m-3` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@2t-18m-1` |
| 20 | $10m+3 \dots 12m-1$ | $-2{\to}-2$ `(2)@t-8m-1` | $-2{\to}-3$ `(4)@3t-30m-6, (3)@2t-18m-3` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@2t-18m-1` |
| 21 | $12m$ | $-2{\to}-2$ `(2)@4m-1` | $-2{\to}-3$ `(4)@6m-6, (2)@6m-1` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@6m-1` |
| 22 | $12m+1$ | $-2{\to}-2$ `(2)@4m` | $-2{\to}-2$ `(4)@6m-3` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(2)@2m+1` |
| 23 | $12m+2$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(1,4)@6m` | $-2{\to}-2$ `(3)@2` | $-2{\to}-1$ `()` |
| 24 | $12m+3$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(4,3)@4` | $-2{\to}-1$ `()` |
| 25 | $12m+4 \dots 14m+1$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(4)@3t-36m-4` | $-1{\to}-1$ `(2)@t-10m` |
| 26 | $14m+2 \dots 15m+1$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(4)@3t-42m-5` |
| 27 | $15m+2 \dots 16m-1$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(3)@2t-30m-3, (2)@t-14m-1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@3t-42m-5` |
| 28 | $16m$ | $-1{\to}-1$ `(1)@6m` | $-1{\to}-2$ `(3)@2m-3, (2)@2m-1` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(4)@6m-4, (2)@6m` |
| 29 | $16m+1$ | $-2{\to}-1$ `()` | $-1{\to}-2$ `(3)@2m-1, (2)@2m` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@6m-1` |
| 30 | $16m+2$ | $-1{\to}-1$ `(2)@1` | $-1{\to}-2$ `(3,2)@2m+1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` |
| 31 | $16m+3$ | $-1{\to}-1$ `(4)@1` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` | $-1{\to}-1$ `(1)@6m` |
| 32 | $16m+4 \dots 18m$ | $-1{\to}-2$ `(2)@t-16m-1, (4)@3t-48m-8` | $-2{\to}-2$ `(2)@t-14m-1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m` |
| 33 | $18m+1$ | $-1{\to}-2$ `(2)@2m, (4)@6m-5` | $-2{\to}-2$ `(2)@4m` | $-2{\to}-1$ `()` | *(ends at $g=36k+6$)* |

#### Table B — Odd $k = 2m + 1$ ($m \ge 3$, i.e. $n = 24m + 12 \ge 84$): 35 Exact Regimes of $L_g$
(Here $d = 3k = 6m+3$; every interior regime mirrors Table A with half-integer shifts at $3k/2$ and $15k/2$.)

| # | $t$ range | $r = 0$ | $r = 1$ | $r = 2$ | $r = 3$ |
|---:|---|---|---|---|---|
| 0 | $0$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(2)@2m+1` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 1 | $1$ | $-1{\to}-2$ `(4,3)@1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 2 | $2 \dots 2m+1$ | $-1{\to}-1$ `(4)@3t-1` | $-1{\to}-1$ `(2)@2m+t+1` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 3 | $2m+2 \dots 3m+1$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(4)@3t-6m-4` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 4 | $3m+2$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(4)@3m+2` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(3)@1, (2)@m+1` |
| 5 | $3m+3 \dots 4m+1$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@3t-6m-4` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(3)@2t-6m-3, (2)@t-2m-1` |
| 6 | $4m+2$ | $-2{\to}-1$ `()` | $-1{\to}-2$ `(4)@6m+2, (2)@6m+3` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(3,2)@2m+1` |
| 7 | $4m+3$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(2,4)@1` | $-2{\to}-2$ `(2)@2m+2` |
| 8 | $4m+4 \dots 6m+2$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(2)@t-4m-2, (4)@3t-12m-8` | $-2{\to}-2$ `(2)@t-2m-1` |
| 9 | $6m+3$ | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(2)@2m+1, (4)@6m+1` | $-2{\to}-3$ `(2)@4m+2, (3)@6m+3` |
| 10 | $6m+4$ | $-3{\to}-2$ `()` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@1` | $-1{\to}-2$ `(4)@1, (2)@4m+3` |
| 11 | $6m+5 \dots 8m+3$ | $-2{\to}-2$ `(3)@2t-12m-8` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@2t-12m-7` | $-1{\to}-2$ `(4)@3t-18m-11, (2)@t-2m-1` |
| 12 | $8m+4$ | $-2{\to}-2$ `(3)@4m` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(3)@4m+1` | $-1{\to}-1$ `(4)@6m+2` |
| 13 | $8m+5$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(2,3)@4m+3` | $-2{\to}-1$ `()` |
| 14 | $8m+6$ | $-1{\to}-2$ `(4,2)@1` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(2)@4m+4, (3)@4m+5` | $-2{\to}-1$ `()` |
| 15 | $8m+7 \dots 9m+4$ | $-1{\to}-2$ `(4)@3t-24m-16, (3)@2t-12m-8` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(2)@t-4m-2, (3)@2t-12m-7` | $-2{\to}-1$ `()` |
| 16 | $9m+5$ | $-1{\to}-2$ `(4)@3m-1, (3)@6m+2` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(2)@5m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 17 | $9m+6 \dots 10m+4$ | $-1{\to}-1$ `(4)@3t-24m-16` | $-1{\to}-1$ `(3)@2t-18m-11` | $-1{\to}-1$ `(2)@t-4m-2` | $-1{\to}-1$ `(1)@6m+3` |
| 18 | $10m+5$ | $-1{\to}-1$ `(4)@6m-1` | $-1{\to}-1$ `(3)@2m-1` | $-1{\to}-2$ `(1,2)@6m+3` | $-2{\to}-2$ `(3)@2m` |
| 19 | $10m+6 \dots 10m+7$ | $-2{\to}-3$ `(2)@t-8m-5, (4)@3t-24m-18` | $-3{\to}-3$ `(3)@2t-18m-12` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@2t-18m-10` |
| 20 | $10m+8 \dots 12m+5$ | $-2{\to}-2$ `(2)@t-8m-5` | $-2{\to}-3$ `(4)@3t-30m-21, (3)@2t-18m-12` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@2t-18m-10` |
| 21 | $12m+6$ | $-2{\to}-2$ `(2)@4m+1` | $-2{\to}-3$ `(4)@6m-3, (2)@6m+2` | $-3{\to}-2$ `()` | $-2{\to}-2$ `(3)@6m+2` |
| 22 | $12m+7$ | $-2{\to}-2$ `(2)@4m+2` | $-2{\to}-2$ `(4)@6m` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(2)@2m+2` |
| 23 | $12m+8$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(1,4)@6m+3` | $-2{\to}-2$ `(3)@2` | $-2{\to}-1$ `()` |
| 24 | $12m+9$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(4,3)@4` | $-2{\to}-1$ `()` |
| 25 | $12m+10 \dots 14m+8$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(4)@3t-36m-22` | $-1{\to}-1$ `(2)@t-10m-5` |
| 26 | $14m+9 \dots 15m+8$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(4)@3t-42m-26` |
| 27 | $15m+9$ | $-1{\to}-2$ `(1,3)@6m+3` | $-2{\to}-2$ `(2)@m+1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@3m+1` |
| 28 | $15m+10 \dots 16m+7$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(3)@2t-30m-18, (2)@t-14m-8` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@3t-42m-26` |
| 29 | $16m+8$ | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-2$ `(3)@2m-2, (2)@2m` | $-2{\to}-1$ `()` | $-1{\to}-2$ `(4)@6m-1, (2)@6m+3` |
| 30 | $16m+9$ | $-2{\to}-1$ `()` | $-1{\to}-2$ `(3)@2m, (2)@2m+1` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(4)@6m+2` |
| 31 | $16m+10$ | $-1{\to}-1$ `(2)@1` | $-1{\to}-2$ `(3,2)@2m+2` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` |
| 32 | $16m+11$ | $-1{\to}-1$ `(4)@1` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` | $-1{\to}-1$ `(1)@6m+3` |
| 33 | $16m+12 \dots 18m+9$ | $-1{\to}-2$ `(2)@t-16m-9, (4)@3t-48m-32` | $-2{\to}-2$ `(2)@t-14m-8` | $-2{\to}-1$ `()` | $-1{\to}-1$ `(1)@6m+3` |
| 34 | $18m+10$ | $-1{\to}-2$ `(2)@2m+1, (4)@6m-2` | $-2{\to}-2$ `(2)@4m+2` | $-2{\to}-1$ `()` | *(ends at $g=36k+6$)* |

#### Terminal 4-Group Collapse on the Upper Envelope ($g = 36k+3, 36k+4, 36k+5, 36k+6$)
Starting from offset $4$ at $g = 36k + 3$, for **every** $k \ge 3$ (uniform across both parities):
- $g = 36k + 3$: $4 \to 2$ via `(1, 2)` at $j = 1$ and `(3)` at $j = 3k$;
- $g = 36k + 4$: $2 \to 1$ via `(2)` at $j = k + 1$ and `(4)` at $j = 3k - 2$;
- $g = 36k + 5$: $1 \to -1$ via `(2)` at $j = 2k + 1$ and `(3, 1)` at $j = 3k$;
- $g = 36k + 6$: $-1 \to -1$ via `(1)` at $j = 3k$.

*Proof of Theorem 6.2 & $s_0(12k) = 4$ for all $k \ge 3$.*
For $k \ge 6$ ($m \ge 3$):
1. Using the quadratic-to-linear identities (§6.1) and the 16-regime closed-form fourth-symbol corridor (Theorem 6.1), every occupancy condition for Symbols $1, 2, 3, 4$ and every candidate hit equation in $[1, 3k]$ reduces to pure linear integer arithmetic in $(m, t)$ over the rational 2D polyhedron $\{m \ge 3,\; a(m) \le t \le b(m)\}$.
2. Exact 2D vertex/ray polyhedral certification (`prove_L_2var.py`, zero floats, zero external solvers) verifies for every regime in Tables A and B ($135$ group-families / $4{,}304$ exact affine checks for even $k \ge 6$; $139$ group-families / $4{,}439$ exact affine checks for odd $k \ge 7$) both that every listed hit carries its exact lower labels followed by an open box and that no other step $j \in [1, 3k]$ is occupied by any of Symbols $1, 2, 3, 4$. Contiguity of the $t$-intervals and equality of boundary offsets prove by induction on $g$ that $L_{36k+3} = -1$, $L_{36k+6} = -2$, and $L_{36k+7} = -1$.
3. The same engine certifies the four terminal upper-envelope transfers $4 \to 2 \to 1 \to -1 \to -1$ for all $k \ge 6$ ($111$ exact checks per parity).
4. Independent cross-verification: `builder/verify_departure.py` (commit `bf4abe183`) independently certifies $L_g$ and the terminal 4-group collapse directly from the un-simplified backtracking definition of `fourth` via strict zero-shift 2-ray partitions ($712+4$ leaves for even $k \ge 14$, $716+4$ leaves for odd $k \ge 15$, plus exact base checks $k = 3 \dots 13$).
5. For the three small cases $k \in \{3, 4, 5\}$ ($n \in \{36, 48, 60\}$), direct step-by-step exact verification confirms $L_{36k+7} = R_{36k+7} = -1$ (and in fact $k = 4, 5$ follow Tables A and B verbatim upon omitting the empty intervals).
6. Combining $L_{36k+7} = -1$, $R_{36k+3} \le 4$ (§6.1), and monotonicity of $W_g$:
   $$-1 = L_{36k+7} \le R_{36k+7} \le W_{36k+6} \circ W_{36k+5} \circ W_{36k+4} \circ W_{36k+3}(4) = -1,$$
   hence $L_{36k+7} = R_{36k+7} = -1$. By Lemma 2.4(4), the predecessor frontier of phase $4$ is empty at generation $3k(36k+7)$, so symbol $n+4$ cannot occur at phase $4$ of any aligned tail, proving $s_0(12k) = 4$ for all $k \ge 3$. $\blacksquare$

### 6.4 Proof of Theorem 4 (Sharp Fifth-Symbol Extinction Depth $n(3n+7)/4$)
Applying the identical exact 2D polyhedral engine (`prove_R_2var.py`) to the right trajectory starting at $R_0 = 4$ certifies all **27 even-$k$** ($107$ group-families, $2{,}491$ checks) and **29 odd-$k$** ($115$ group-families, $2{,}675$ checks) regimes for all $k \ge 6$ (independently certified by builder's `verify_right_path.py` / `right_path_cert.json` at commit `cc571ba31` in $451 + 449$ zero-shift leaves with $6/6$ planted mutants caught, plus direct verification for $k = 3, 4, 5$). In particular, for every $k \ge 3$:
- At the entry to the final group $g = 36k + 6$: $L_{36k+6} = -2 < -1 = R_{36k+6}$.
- Inside group $g = 36k + 6$: the left path from $-2$ has **zero hits** across $1 \le j \le 3k$, while the right path from $-1$ has a **single hit** (Symbol $1$) at the **exact last step $j = 3k$** (dropping offset $-1 \to -2$).
- Therefore for every $0 \le j < 3k(36k+7)$, $B^j(-1) < B^j(4)$ (nonempty frontier), and at $j = 3k(36k+7) = n(3n+7)/4$, $B^j(-1) = B^j(4)$ (first empty generation). $\blacksquare$

---

## 7. Finite Base Cases ($n = 12$ and $n = 24$)

1. **$n = 12$ ($s_0(12) = 5$):**
   - By Theorem 4.5, symbols $12, 13, 14, 15$ are purely periodic from $t = 0$ with least period $P_4(12) = 13^2 \cdot 7 \cdot 5 = 5{,}915$.
   - Tracing symbol $16$ (minimum gap $17$) forward from $t = 4$ over the $4$-symbol word returns to $t = 5{,}919 = P_4(12) + 4$ after exactly $341$ uses. Hence the first five symbols $\{12, 13, 14, 15, 16\}$ are purely periodic from $t = 0$ with period $5{,}915$, and by Lemma 2.4(2), $a_{12}(Q + s) = 12 + s$ for $0 \le s \le 4$.
   - Tracing symbol $17$ (minimum gap $18$) backward from open endpoints $(-1, 5)$ over the resulting $5$-symbol $5{,}915$-periodic word merges in **5 steps** at $t = -92$ ($B_6^5(-1) = B_6^5(5) = -92$). By Lemma 2.4(4), symbol $17$ cannot recur at phase $5$, proving $a_{12}(Q + 5) \ne 17$ and $s_0(12) = 5$. (Direct full-row computation also confirms $L(12) = 5{,}915$, $T_0(12) = 2{,}820$, aligned prefix `12, 13, 14, 15, 16, 18`.)
2. **$n = 24$ ($s_0(24) = 4$):**
   - By Theorem 4.5, the first four symbols $\{24, 25, 26, 27\}$ recur at phases $0, 1, 2, 3$ with least period $P_4(24) = 25^2 \cdot 13 \cdot 9 = 73{,}125$.
   - Running the inverse threshold map $B$ for symbol $28$ (minimum gap $29$) from $(-1, 4)$ over the $4$-symbol periodic word merges at exact generation $468$ ($B^{468}(-1) = B^{468}(4)$). By Lemma 2.4(4), $a_{24}(Q + 4) \ne 28$, proving $s_0(24) = 4$. (Full-row check confirms $L(24) = 73{,}125$, $T_0(24) = 134{,}500$, aligned prefix `24, 25, 26, 27, 39`.)

Combining Propositions 3.2, 3.4, 5.1, Theorem 6.2, and §7 completes the proof of Theorem 2 for every $n \ge 3$. $\blacksquare$

---

## 8. Verification Receipts & Lean 4 Formalization Architecture

1. **Independent Exact Verification Receipts:**
   - Lead Theorist symbolic provers (`.runs/pod-self-banning-rows-opening-run-depar-theorist/`):
     - `sub-fourth/TestFourth.lean` (zero-import pure-kernel Lean 4 proof of Patterns 1–3, compiled cleanly, axioms `{propext, Classical.choice, Quot.sound}`).
     - `prove_corridor_16.py` (exact 2D polyhedral proof of Theorem 6.1 for all $k \ge 3$: 27 sub-regimes, 29 leaves, anchor `carry(R-30k)=(1,1)`).
     - `prove_L_2var.py` (exact $\mathbb{Q}^2$ polyhedral proof of Tables A & B for all $k \ge 6$: 34 even + 35 odd regimes, $4{,}304 + 4{,}439$ checks + terminal 4-group $R$ collapse $111+111$ checks + $k = 3, 4, 5$ exact step-by-step verification).
     - `prove_R_2var.py` (exact $\mathbb{Q}^2$ polyhedral proof of right path $R_g$: 27 even + 29 odd regimes, $2{,}491 + 2{,}675$ checks, proving sharp merger depth $n(3n+7)/4$).
   - Builder standalone exact verifiers (`pods/self-banning-rows-opening-run-departure/builder/verify_departure.py` at commit `bf4abe183`, 10/10 planted mutants caught; `builder/verify_right_path.py` at commit `cc571ba31`, 6/6 planted mutants caught): independently verify all components via 266 Farkas vectors (Component A), 32 zero-shift leaves (Component B), 1,436 zero-shift leaves directly from backtracking `fourth` for $k \ge 14$ (Component C), 900 zero-shift leaves for $R_g$ (sharp extinction depth $n(3n+7)/4$), and exact base cases $k = 1 \dots 13$ + literal greedy cross-checks (Component D).
2. **100% Pure-Kernel Lean 4 Formalization (`pods/self-banning-rows-opening-run-departure/lean/`):**
   - **Verification Gate (`ourotrix check-lean`):** `status: PASS`, `mode: full_kernel_build`, `declarations_verified: 33`, `kernel_bound: true`, `kernel_fidelity.ok: true` (`0` errors), `sanity.ok: true` (`14` non-vacuity witnesses, `19` positive tests, `16` negative tests, `0` errors), `allow_native_decide: false`, `0` warnings, `0 sorry`, `0 axiom`, `0 native_decide`, `0` Mathlib imports, `0` `set_option` overrides, `autoImplicit = false`, `module` headers on all 17 files (`11,641` total lines, max `2,489` lines in `FourthSymbol.lean`).
   - **Signed Receipt Hashes (`.runs/pod-self-banning-rows-opening-run-depar-theorist/check-lean-receipt.json`):**
     - `sources_sha256`: `dd0ad8d05aa3d84a1f6c040e80f13230fef6c78329404a6f57e11e70f6deb20d`
     - `axioms_stdout_sha256`: `68108041201facfaa440066a6befe5df54d97fb8a49ac6fdfa8d1915afd03e65`
     - `fidelity_evidence_sha256`: `6c78da857365c3fee74ac7c4caa0df378092416882de6f73f184e4c419968636`
   - **Verified Module Architecture (17 pure-`Init` `.lean` files):**
     - `Spec.lean` (375 lines): primary specification (`IsBanned`, `IsSelfBanningRow`, computable `selfBanningRow`, `IsEventualPeriodFrom`, `IsLeastEventualPeriod`, `IsAlignedMultiple`, `HasDepartureIndex`, `expectedDeparture`, `leastNonDivisor`, `rowProj`), `selfBanningRow_spec`, `isSelfBanningRow_unique`, `hasDepartureIndex_unique`, `expectedDeparture_eq_min_leastNonDivisor`.
     - `Sanity.lean` (217 lines): 49 pure-kernel sanity, positive/negative definition tests, and exact kernel-bound non-vacuity witnesses for all `Spec` declarations.
     - `Periodicity.lean` (1,371 lines): `opening_run`, `first_symbol_iff`, `row_upper_bound`, `eventually_periodic`, `exists_aligned_multiple`, `aligned_eq_of_pure_proj_lt`, `no_recurrence_of_bchain_merge_upto`, `row_one_purely_periodic`, `row_two_purely_periodic`.
     - `SmallResidues.lean` (1,509 lines): `second_symbol_iff`, `rowProj_two_least_period`, `third_symbol_iff`, `rowProj_three_least_period`, `odd_no_third_at_aligned`, `even_not_div3_no_fourth_at_aligned`.
     - `FourthSymbol.lean` (2,489 lines): 3-obstruction exclusion (`[123]`, `[12];[23]`, `[2];[2];[23]`), `sched_invariant`, `fourth_symbol_iff_of_lower`, `rowProj_four_least_period_of_lower`, `alignedMultiple_opening_four_of_lower`, `six_mod_twelve_no_fifth_of_lower`.
     - `FourthCorridor.lean` (1,041 lines): 16-regime closed-form negative corridor for all $k \ge 3$ and $1 \le s \le 30k - 1$ (`corridor_anchor`, `corridor_offset_exact`, `corridor_carry_transition`).
     - `TwelveKBase.lean` (540 lines): `Int`-coordinate 4-symbol occupancy oracle `occ4Cf`, exact quadratic-to-linear mod/div identities for $Q_g$, 0/1/2-hit group transfers, upper-envelope lemma.
     - `TwelveKReflect.lean` (959 lines): verified pure-`Int` 2D Fourier–Motzkin reflection engine (`Aff2`, `isUnsat1D`, `isUnsat`, `alwaysGe0/Gt0/Lt0/Eq0/Ne0`, `exactDivConst`, CPS combinators `branchAddGe0`, `branchSign`, `branchDivMod`, `branchCorridorV`).
     - `TwelveKChecker.lean` (1,495 lines): verified reflective group/regime/chain/terminal-$R$ checker and master soundness theorem `merge_of_chain_and_terminal` (with exact corridor lower bound).
     - `TwelveKEven.lean` (118 lines) & `TwelveKOdd.lean` (119 lines) & `TwelveKTables.lean` (36 lines): declarative 34 even-$k$ regimes, 35 odd-$k$ regimes, and 4+4 terminal-$R$ groups verified by pure-kernel `decide`, proving `twelve_k_merge_ge6` for all $k \ge 6$.
     - `CorridorBridge.lean` (822 lines): unconditional `fourth_symbol_iff`, `rowProj_four_least_period`, `alignedMultiple_opening_four`, `six_mod_twelve_no_fifth`, corridor bridge to `occ4Cf`, and `twelve_k_no_fifth_of_cf_merge`.
     - `FiniteCases.lean` (372 lines): logarithmic-depth pure-kernel backward stepper `bIterPows` and bitmask-backed periodic verifier proving `twelve_k_merge_345` ($k = 3, 4, 5$), `twentyfour_no_fifth_at_aligned` ($n = 24$), `twelve_fifth_at_aligned` and `twelve_no_sixth_at_aligned` ($n = 12$).
     - `Basic.lean` (116 lines), `Verify.lean` (45 lines), `SelfBanningRowsOpeningRunDeparture.lean` (17 lines): master assembly proving `twelve_k_no_fifth_at_aligned`, `departure_index_exact`, and `departure_eq_min_leastNonDivisor`, with `#print axioms` on all 33 exported/spec theorems confirming strict confinement to `{propext, Classical.choice, Quot.sound}`.
