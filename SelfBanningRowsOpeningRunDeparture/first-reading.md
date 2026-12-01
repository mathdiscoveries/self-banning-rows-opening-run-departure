# Phase 1 blind first reading: `SelfBanningRowsOpeningRunDeparture` (`Challenge.lean`)

Seat: `lean-auditor-blind` (anthropic, claude-opus-5-5). Spec author: google, gemini (agy).

Inputs read for this phase: `inputs/Challenge.lean` (282 lines, 15 definitions, 30
theorems, every proof `sorry`) and `inputs/report.md` (485 lines). The back-translation, the
fidelity packet, `Sanity.lean`, `Verify.lean` and `statement-hashes.json` were NOT opened before
this file was written.

Independent numerical cross-check run in this phase (my own scripts, plain Python, no Lean):

- A literal transcription of `isBannedRev` / `firstUnbannedRev` / `selfBanningRevPrefix` /
  `selfBanningRow` agrees with a direct brute-force implementation of the banning rule for
  `n = 0..12`, `t < 400`.
- Brute-force rows `n = 1..26`: least eventual period `L`, threshold `T0`, least aligned multiple
  `Q`, and departure index. Every `n = 3..26` gives the departure index predicted by
  `expectedDeparture` (2 for odd, 3 for even with `3 ∤ n`, 4 for `n = 6, 18, 24`, 5 for `n = 12`).
  Row 1: `L = 4`, `T0 = 0`, word `1, 2, 1, 3`. Row 2: `L = 36`, `T0 = 0`. Row 12: `L = 5915`,
  `T0 = 2820`, aligned prefix `12, 13, 14, 15, 16, 18`. Row 24: `L = 73125`, `T0 = 134500`,
  aligned prefix `24, 25, 26, 27, 39`. All match the report's §7 numbers. Every row satisfies
  `max ≤ (n+1)^2`.
- `expectedDeparture n = min (leastNonDivisor n) 4` (literal transcription) for every
  `3 ≤ n ≤ 5000`, `n ≠ 12`; `leastNonDivisor 12 = 5`.
- Least pure periods of the projections: `rowProj n 2` has least period `(n+1)^2` for
  `n = 1..12`; `rowProj (2h) 3` has least period `(2h+1)^2 (h+1)` for `h = 1..6`;
  `rowProj (6k) 4` has least period `(6k+1)^2 (3k+1)(2k+1)` for `k = 1, 2` (588 and 5915).

These numbers are a sanity check on my reading of the definitions, not a proof of anything.

---

## A. Definitions (15)

| # | Definition | My reading | Report source | Provisional fidelity |
|---|---|---|---|---|
| D1 | `IsBanned a t v` | `∃ s, s < t ∧ t ≤ s + v ∧ a s = v`: `v` occurred at some index `s ∈ [t - v, t - 1] ∩ ℕ`. No Nat subtraction; the `max(0, t - v)` clipping is built in because `s : Nat`. | §1, "banned at time t iff there exists s < t with t ≤ s + v and a_n(s) = v"; also the recursive window `a_n(max(0,t-v)), …, a_n(t-1)`. | exact |
| D2 | `IsSelfBanningRow n a` | `∀ t, n ≤ a t ∧ ¬ IsBanned a t (a t) ∧ ∀ v, n ≤ v → v < a t → IsBanned a t v`: `a t` is the least unbanned `v ≥ n`. At `t = 0` nothing is banned (no `s < 0`), so `a 0 = n`, matching `a_n(0) = n`. | §1 recursive definition. | exact |
| D3 | `isBannedRev xs v rem` | Boolean: does `v` occur among the first `rem` entries of `xs`? With `xs = [a(t-1), …, a(0)]` and `rem = v` this is exactly "`v` occurs in `a(max(0,t-v)) … a(t-1)`". Structural recursion, terminates. | §1 window. | exact (helper) |
| D4 | `firstUnbannedRev pre v fuel` | Tests `v, v+1, …` for bannedness, at most `fuel` tests, returns the first unbanned, or `v + fuel` when fuel runs out. Called with `v = n`, `fuel = t`. Fuel is sufficient: at time `t` the prefix has `t` entries, so if `n, …, n+t-1` are all banned they are the `t` distinct prefix entries and `n + t` does not occur, hence is unbanned; the fallback return value is therefore the true minimum. No junk from fuel exhaustion. | §1. | exact (helper) |
| D5 | `selfBanningRevPrefix n t` | `[a(t-1), …, a(0)]` built by consing the value computed from the shorter prefix. Length `t`. | §1. | exact (helper) |
| D6 | `selfBanningRow n t` | `firstUnbannedRev (selfBanningRevPrefix n t) n t`; consistent with D5 (head of prefix `t+1` is this value). Literal transcription agrees with brute force (see above). Row `n = 0` is the junk row `0, 0, 0, …` (0 is never banned since `t ≤ s + 0` with `s < t` is impossible); every theorem that uses the row semantically needs `n ≥ 1` or is true for `n = 0` as well (C07). | §1, OEIS A398589 row `n`. | exact |
| D7 | `IsEventualPeriodFrom a L T` | `0 < L ∧ ∀ t ≥ T, a (t + L) = a t`. | Th. 1(3), Lemma 2.4. | exact |
| D8 | `IsEventualPeriod a L` | `∃ T, IsEventualPeriodFrom a L T` (positivity included). | Th. 1(3). | exact |
| D9 | `IsLeastEventualPeriod a L` | `L` is an eventual period and `L ≤ L'` for every eventual period `L'` (all positive). | Th. 1(3) "least eventual period L(n) > 0". | exact |
| D10 | `IsAlignedMultiple a Q` | `∃ L, IsLeastEventualPeriod a L ∧ L ∣ Q ∧ IsEventualPeriodFrom a L Q`. Since the least period is unique, the existential over `L` is harmless. `Q = 0` is allowed exactly when `a` is purely periodic, consistent with the report (`Q ∈ ℕ`). The report restricts the definition to `n ≥ 3`; the Lean definition is for any `a`, which is only more general and is used that way in Lemma 2.4(1). | §1 "aligned periodic multiple", Lemma 2.4(1). | exact |
| D11 | `HasDepartureIndex n s` | (some aligned `Q` exists) ∧ for every aligned `Q`: `a(Q+i) = a(i)` for all `i < s` and `a(Q+s) ≠ a(s)`. This is "`s = min{s : a(Q+s) ≠ a(s)}` for every aligned `Q`", with the existence clause preventing a vacuous truth. Well-definedness and independence from `Q` are packed into the universal quantifier. | §1 definition of `s_0(n)`, Th. 2 "well-defined, independent of the choice of aligned periodic multiple Q". | exact |
| D12 | `expectedDeparture n` | `if n = 12 then 5 else if n % 2 = 1 then 2 else if n % 3 ≠ 0 then 3 else 4`. Branch order: `n = 12` first, so 12 never reaches the `6 ∣ n` branch; odd → 2; even with `3 ∤ n` → 3; even with `3 ∣ n` (i.e. `6 ∣ n`), `n ≠ 12` → 4. Nat `%` with literal divisors 2 and 3, no division by zero. Junk at `n = 0, 1, 2` is `4, 2, 3`; every use is guarded by `3 ≤ n`. | Th. 2 case table. | exact |
| D13 | `leastNonDivisorAux n d fuel` | Tests `d, d+1, …` for `d ∣ n`, at most `fuel` tests, returns the first non-divisor or `d + fuel`. | Th. 2, OEIS A007978. | exact (helper) |
| D14 | `leastNonDivisor n` | `leastNonDivisorAux n 1 (n + 1)`. For `n ≥ 1`, `n + 1 ∤ n`, so the search terminates inside its budget at the true least non-divisor `m(n) ≤ n + 1`. Starts at `d = 1`, so `0 ∣ n` never arises. Junk at `n = 0` is `2`; unused (all uses need `n ≥ 3`). | Th. 2 `m(n) = min{d ≥ 1 : d ∤ n}`. | exact |
| D15 | `rowProj n K t` | `a_n(t)` if `a_n(t) < n + K`, else `0`. Since `a_n(t) ≥ n ≥ 1` whenever `n ≥ 1`, the sentinel `0` never collides with a kept symbol; every theorem using `rowProj` has `n ≥ 1` (`n`, `2h` with `h ≥ 1`, `6k` with `k ≥ 1`). Periodicity of `rowProj n K` is exactly joint periodicity of the positions of `n, …, n+K-1`. | Lemma 2.4(3) projection `a_{n,<K}` with `⊥`; Th. 3 "first K symbols … joint period". | exact |

Unflagged-hazard sweep over the definitions: no Nat subtraction (only inside a docstring), no
`/`, no division by zero, `∣` only with a positive left argument where it matters (`L > 0` in
D10 by D9/D7, `d ≥ 1` in D13), fuel provably sufficient in D4 and D14 on the used domain, junk
values (row 0, `expectedDeparture` and `leastNonDivisor` below 3) never reach a theorem's
hypotheses.

---

## B. Theorems (30), in `Challenge.lean` order

Notation: `a_n = selfBanningRow n`.

**C01 `departure_index_exact` (n ≥ 3): `HasDepartureIndex n (expectedDeparture n)`.**
Report Theorem 2 (case table). Quantifier `n ≥ 3` matches; well-definedness (existence of an
aligned `Q` plus the minimality condition) and independence from `Q` are both inside D11; the
four cases match D12 exactly, including the `n = 12` exception. Also implies the "In particular,
no row n ≥ 3 is purely periodic" remark (if `a_n` were purely periodic, `Q = 0` would be aligned
and no departure could exist). Provisional: **exact**, main.

**C02 `departure_eq_min_leastNonDivisor` (n ≥ 3, n ≠ 12): `HasDepartureIndex n (min (leastNonDivisor n) 4)`.**
Report Theorem 2 "Equivalently, for every n ≥ 3 with n ≠ 12, s_0(n) = min(m(n), 4)". Hypotheses
and the `n ≠ 12` exclusion match. **exact**, main.

**C03 `expectedDeparture_eq_min_leastNonDivisor` (n ≥ 3, n ≠ 12): `expectedDeparture n = min (leastNonDivisor n) 4`.**
The arithmetic identity behind the word "Equivalently" in Theorem 2: the case formula equals
`min(m(n), 4)`. Pure arithmetic about two definitions; checked numerically to 5000. **exact**,
auxiliary.

**C04 `hasDepartureIndex_unique`: `HasDepartureIndex n s₁ → HasDepartureIndex n s₂ → s₁ = s₂`.**
Uniqueness half of "s_0(n) is well-defined". All `n`, no hypothesis needed (both indices are the
first disagreement for the same existing `Q`). **exact**, well-definedness (main per the brief's
list).

**C05 `selfBanningRow_spec`: `IsSelfBanningRow n (selfBanningRow n)`.**
The computable row satisfies the §1 specification for every `n` (including the junk row 0, where
it is also true). Existence half of the §1 definition. **exact**, main (definition existence).

**C06 `isSelfBanningRow_unique`: two sequences meeting `IsSelfBanningRow n` are equal.**
Uniqueness half of "defined recursively" in §1. **exact**, main (definition uniqueness).

**C07 `opening_run` (s ≤ n): `a_n s = n + s`.**
Theorem 1(1) / Lemma 2.1: for `0 ≤ s ≤ n`. Lean drops `n ≥ 1`; at `n = 0` the only case is
`s = 0`, `a_0 0 = 0`, true. Slightly more general, same content. **exact**, main.

**C08 `row_upper_bound` (n ≥ 1, t): `a_n t ≤ (n+1)^2`.**
Theorem 1(2) / Lemma 2.3. **exact**, main.

**C09 `eventually_periodic` (n ≥ 1): `∃ L, IsLeastEventualPeriod a_n L`.**
Theorem 1(3) existence: `a_n` is eventually periodic and has a least eventual period `L(n) > 0`.
Positivity comes from D7. "unique" and "divides every eventual period" are separate theorems
(C11, C10). **exact** for the existence clause, main.

**C10 `leastEventualPeriod_dvd` (any `a`): least `L` divides every eventual period `P`.**
Lemma 2.4(1) first half, and the "L(n) divides every eventual period" clause of Theorem 1(3)
(specialization to `a_n`). `P > 0` is built into D8. **exact**, main (Theorem 1(3) clause).

**C11 `leastEventualPeriod_unique` (any `a`).**
The word "unique" in Theorem 1(3). Logically trivial from D9 (two least elements are `≤` each
other). **exact**, main (Theorem 1(3) clause).

**C12 `exists_aligned_multiple` (n ≥ 1): `∃ Q, IsAlignedMultiple a_n Q`.**
Not stated as a sentence of its own in the report; it is the existence part of "s_0(n) is
well-defined" in Theorem 2 (stated there for `n ≥ 3`; Lean gives `n ≥ 1`, more general) and
follows from Theorem 1(3). **exact** for that existence clause; well-definedness (main per the
brief's list), or auxiliary. Decide in Phase 2.

**C13 `alignedMultiple_eq` (any `a`): two aligned multiples give equal tails `a(Q₁+s) = a(Q₂+s)`.**
Lemma 2.4(1) second half; underpins "independent of the choice of aligned periodic multiple Q".
**exact**, well-definedness.

**C14 `row_one_purely_periodic`: `IsEventualPeriodFrom a_1 4 0 ∧ IsLeastEventualPeriod a_1 4`.**
Theorem 1(4) for `n = 1`: purely periodic (`T_0 = 0`) with least period 4. The repeating word
`[1, 2, 1, 3]` is not restated in the theorem; it is a closed finite computation of `a_1 0..3`
(confirmed numerically). **exact** for "purely periodic, least period 4"; scope note for the
word. Main. Zero binders.

**C15 `row_two_purely_periodic`: same with `n = 2`, period 36.**
Theorem 1(4) for `n = 2`. **exact**, main. Zero binders.

**C16 `first_symbol_iff` (n ≥ 1, t): `a_n t = n ↔ (n+1) ∣ t`.**
Theorem 3(1) first clause / Lemma 2.2. `n + 1 ≥ 2` so no `0 ∣` issue. "least period P_1 = m" is
an immediate reading of the iff and is not separately stated. **exact**, main.

**C17 `rowProj_two_periodic` (n ≥ 1, t): `rowProj n 2 (t + (n+1)^2) = rowProj n 2 t`.**
Theorem 3(1) "purely periodic from t = 0" with period `m^2`, `m = n+1`. **exact**, main.

**C18 `rowProj_two_least_period` (n ≥ 1): `IsLeastEventualPeriod (rowProj n 2) ((n+1)^2)`.**
Theorem 3(1) "least joint period P_2 = m^2". The report's "least joint period" is a least pure
period; for a purely periodic function (C17) every eventual period is a pure period
(`f(t+L) = f(t+kP+L) = f(t+kP) = f(t)` with `kP ≥ T`), so least eventual period = least pure
period. **exact**, main.

**C19 `rowProj_three_periodic` (h ≥ 1, t): period `(2h+1)^2 (h+1)` for `rowProj (2h) 3`.**
Theorem 3(2), even `n = 2h ≥ 2`, `m = 2h+1`, `P_3 = m^2(h+1)`. Parametrization by `h` covers
exactly the even `n ≥ 2`. **exact** for periodicity. The count "n(n+1)/2 uses of n+2 per period"
is not formalized (scope note). Main.

**C20 `rowProj_three_least_period` (h ≥ 1).** Same, least period. **exact**, main.

**C21 `rowProj_four_periodic` (k ≥ 1, t): period `(6k+1)^2 (3k+1)(2k+1)` for `rowProj (6k) 4`.**
Theorem 3(3): `6 ∣ n`, `n = 6k`, `h = 3k`, `c = 2k`, `P_4 = m^2(h+1)(c+1)`. The report says
"every n divisible by 6", which literally includes `n = 0`; `n = 0` is excluded by `k ≥ 1`,
matching the report's own §4 convention `n = 6k (k ≥ 1)` and the global `n ≥ 1`. **exact** for
periodicity; the count `binom(n+2, 3)` is not formalized (scope note). Main.

**C22 `rowProj_four_least_period` (k ≥ 1).** Same, least period. **exact**, main.

**C23 `odd_no_third_at_aligned` (n ≥ 3, `n % 2 = 1`, aligned Q): `a_n(Q+2) ≠ n+2`.**
Report Proposition 3.2 states "s_0(n) = 2"; its proof concludes "a_n(Q+2) ≠ n+2". The Lean
theorem states exactly that concluding inequality for every odd `n ≥ 3` and every aligned `Q`.
On its own it gives `s_0(n) ≤ 2` (via `a_n(2) = n+2`, C07); the replay `a_n(Q) = n`,
`a_n(Q+1) = n+1` is not part of C23, but the full statement `s_0(n) = 2` for odd `n ≥ 3` is the
odd case of C01. So: **exact** against the concluding inequality, **weaker** if quoted against
the sentence "For every odd n ≥ 3, s_0(n) = 2." Phase 2 must choose the quote honestly. `n % 2 = 1`
is a correct oddness encoding. Main (Proposition 3.2 content).

**C24 `even_not_div3_no_fourth_at_aligned` (n ≥ 4, `n % 2 = 0`, `n % 3 ≠ 0`, aligned Q): `a_n(Q+3) ≠ n+3`.**
Proposition 3.4 ("even n ≥ 4 with 3 ∤ n"), same structure as C23: exact for the inequality,
weaker than the sentence "s_0(n) = 3" on its own; the full statement is a case of C01. Domain
`n ≥ 4` even with `3 ∤ n` is exactly the report's. Note the report's proof of 3.4 does not write
"a_n(Q+3) ≠ n+3" as a standalone sentence except inside "so a_n(Q+3) ≠ n+3 and s_0(n) = 3"
(I need to check the exact wording in Phase 2). Main.

**C25 `alignedMultiple_opening_four` (k ≥ 1, aligned Q for row 6k, s < 4): `a_{6k}(Q+s) = 6k+s`.**
Report Proposition 5.1 proof, first line: "By Theorem 4.5 and Lemma 2.4(2), a_n(Q + s) = n + s
for s ∈ {0, 1, 2, 3}", for every `n = 6k` (used also at `n = 12` in §7 and for `12k`). **exact**.
Main or supporting: it is the replay half of Propositions 5.1, 6.x and §7. Decide in Phase 2.

**C26 `six_mod_twelve_no_fifth` (k ≥ 1, `k % 2 = 1`, aligned Q): `a_{6k}(Q+4) ≠ 6k+4`.**
Proposition 5.1 (`n = 6k`, `k` odd, i.e. `n ≡ 6 mod 12`); proof concludes "proving
a_n(Q+4) ≠ n+4 and s_0(n) = 4". Exact for the inequality; together with C25 and C07 it gives
`s_0 = 4` (and C01 states it outright). `k % 2 = 1` correct. Main.

**C27 `twelve_k_no_fifth_at_aligned` (k ≥ 3, aligned Q for row 12k): `a_{12k}(Q+4) ≠ 12k+4`.**
§6.3 conclusion "symbol n+4 cannot occur at phase 4 of any aligned tail, proving s_0(12k) = 4 for
all k ≥ 3". Exact for the "cannot occur at phase 4 of any aligned tail" clause. Theorem 4's
sharpness (frontier nonempty for every `j < n(3n+7)/4`, first empty at exactly
`j* = 3k(36k+7)`) is NOT formalized anywhere in `Challenge.lean` (the inverse threshold map `B`
is not even defined): scope note, Theorem 4 is unformalized as stated. Main (the
`n = 12k ≥ 36` fifth-symbol law).

**C28 `twentyfour_no_fifth_at_aligned` (aligned Q for row 24): `a_24(Q+4) ≠ 28`.**
§7.2 "a_24(Q + 4) ≠ 28, proving s_0(24) = 4". Exact for the inequality. The merger generation
468 (Theorem 4's `n = 24` clause) is not formalized: scope note. Main.

**C29 `twelve_fifth_at_aligned` (aligned Q for row 12): `a_12(Q+4) = 16`.**
§7.1: `a_12(Q+s) = 12+s` for `0 ≤ s ≤ 4`; the `s < 4` part is C25 at `k = 2`, `s = 4` is C29.
Exact for the `s = 4` sub-claim. The "341 forward uses, t = 5919" detail is not formalized: scope
note. Main.

**C30 `twelve_no_sixth_at_aligned` (aligned Q for row 12): `a_12(Q+5) ≠ 17`.**
§7.1 "proving a_12(Q + 5) ≠ 17 and s_0(12) = 5". Exact for the inequality; `a_12(5) = 17` by
C07, so with C25/C29 this gives `s_0(12) = 5` (also C01). The "merges in 5 steps at t = -92" is
not formalized: scope note. Main.

---

## C. Phase 1 summary

- Definitions: 15 of 15 read as exact transcriptions of the report's notions (helpers D3, D4,
  D5, D13 exact as computations; fuel sufficient; no Nat-subtraction, division or sentinel
  hazards on the used domain).
- Theorems: 30 of 30 are true-to-the-report formal statements of the sub-claims they encode. No
  statement is vacuous on its face (each has satisfiable hypotheses; the aligned-`Q`
  theorems rely on C12 for non-vacuity, which Phase 2 checks against `Sanity.lean`).
- Quote risk for Phase 2: C23, C24, C26 (and C27, C28, C30) encode the decisive inequality of
  each departure proposition, not the full sentence "s_0(n) = k". Quoting the bare proposition
  sentence would make them **weaker**; quoting the report's concluding inequality makes them
  **exact**. The full "s_0(n) = k" statements are exact in C01.
- Not formalized as standalone statements (scope, honest reporting needed): Theorem 4 sharpness
  and the inverse threshold map `B`; the merger generation 468 at `n = 24`; the `n = 12` details
  (341 uses, `t = 5919`, generation 5 at `t = -92`); the per-period use counts `n(n+1)/2` and
  `binom(n+2, 3)` in Theorem 3(2)-(3); the explicit word `[1, 2, 1, 3]`; the explicit clock
  formulas of Proposition 3.1, Proposition 3.3 and Theorem 4.5; Lemma 2.4(2)-(4); the Theorem
  6.1/6.2 regime tables. The report's §8 counts (33 declarations verified, 14 non-vacuity
  witnesses, 19 positive / 16 negative tests) are to be compared against the actual
  `Sanity.lean` / `Verify.lean` in Phase 2.
- Provisional verdict: no blocking red found in Phase 1.
