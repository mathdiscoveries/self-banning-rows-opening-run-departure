/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Self-Banning Rows (OEIS A398589) Opening-Run Departure Index

Self-contained pure core Lean 4.35 specification (zero Mathlib imports) for row `n`
of the self-banning triangle (OEIS A398589) and its opening-run departure index `s₀(n)`:

* Primary definitions (`IsBanned`, `IsSelfBanningRow`, `selfBanningRow`,
  `IsEventualPeriodFrom`, `IsEventualPeriod`, `IsLeastEventualPeriod`,
  `IsAlignedMultiple`, `HasDepartureIndex`, `expectedDeparture`,
  `leastNonDivisor`, `rowProj`), with zero `by` tactic blocks inside definitions
  and zero `Nat` subtraction in the banning predicate.
* All 30 compared theorems: the main departure-index law (`departure_index_exact`,
  `departure_eq_min_leastNonDivisor`), row specification and uniqueness, opening run,
  quadratic upper bound, unconditional eventual periodicity and least-period
  divisibility/uniqueness, pure periodicity of rows `n = 1` and `n = 2`, exact
  projected least periods `P₁, P₂, P₃, P₄`, and fifth/sixth-symbol behavior across
  all residue classes (`n` odd, `n` even with `3 ∤ n`, `n ≡ 6 mod 12`, `n = 12`,
  `n = 24`, and `n = 12k ≥ 36`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-- Value `v` is banned at time `t` in sequence `a` iff `v` occurs among the preceding `v` terms
(ignoring negative indices): `∃ s < t, t ≤ s + v ∧ a s = v`. -/
def IsBanned (a : Nat → Nat) (t v : Nat) : Prop :=
  ∃ s : Nat, s < t ∧ t ≤ s + v ∧ a s = v

/-- Sequence `a : Nat → Nat` is row `n` of the self-banning triangle (OEIS A398589): for every `t`,
`a t` is the least integer `v ≥ n` that is not banned at time `t`. -/
def IsSelfBanningRow (n : Nat) (a : Nat → Nat) : Prop :=
  ∀ t : Nat, n ≤ a t ∧ ¬ IsBanned a t (a t) ∧ ∀ v : Nat, n ≤ v → v < a t → IsBanned a t v

/-- Check whether `v` appears in the first `rem` entries of a reverse-ordered prefix `revPrefix`
(where entry `j` of `revPrefix` stores `a (t - 1 - j)`). -/
def isBannedRev : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | _, _, 0 => false
  | x :: xs, v, rem + 1 => (x == v) || isBannedRev xs v rem

/-- Search upward from `v` for the least unbanned value in `revPrefix`, with search budget `fuel`. -/
def firstUnbannedRev (revPrefix : List Nat) : Nat → Nat → Nat
  | v, 0 => v
  | v, fuel + 1 =>
    if isBannedRev revPrefix v v then firstUnbannedRev revPrefix (v + 1) fuel
    else v

/-- Reverse prefix `[a (t - 1), a (t - 2), ..., a 0]` of length `t` for row `n`. -/
def selfBanningRevPrefix (n : Nat) : Nat → List Nat
  | 0 => []
  | t + 1 =>
    let prev := selfBanningRevPrefix n t
    firstUnbannedRev prev n t :: prev

/-- Row `n` of OEIS A398589: `a 0 = n` and `a t` is the least integer `v ≥ n` not occurring
among the preceding `v` terms `a (t - v), ..., a (t - 1)` (ignoring negative indices). -/
def selfBanningRow (n t : Nat) : Nat :=
  firstUnbannedRev (selfBanningRevPrefix n t) n t

/-- `L > 0` is an eventual period of `a` starting from threshold `T`. -/
def IsEventualPeriodFrom (a : Nat → Nat) (L T : Nat) : Prop :=
  0 < L ∧ ∀ t : Nat, T ≤ t → a (t + L) = a t

/-- `L` is an eventual period of `a`. -/
def IsEventualPeriod (a : Nat → Nat) (L : Nat) : Prop :=
  ∃ T : Nat, IsEventualPeriodFrom a L T

/-- `L` is the least eventual period of `a`. -/
def IsLeastEventualPeriod (a : Nat → Nat) (L : Nat) : Prop :=
  IsEventualPeriod a L ∧ ∀ L' : Nat, IsEventualPeriod a L' → L ≤ L'

/-- `Q` is an aligned periodic multiple for `a`: `L` is the least eventual period of `a`,
`L ∣ Q`, and `a (t + L) = a t` for all `t ≥ Q`. -/
def IsAlignedMultiple (a : Nat → Nat) (Q : Nat) : Prop :=
  ∃ L : Nat, IsLeastEventualPeriod a L ∧ L ∣ Q ∧ IsEventualPeriodFrom a L Q

/-- `s` is the opening-run departure index of row `n` (well-defined for `n ≥ 3`): an aligned
periodic multiple `Q` exists, and for every aligned periodic multiple `Q`, `a (Q + i) = a i`
for all `i < s` while `a (Q + s) ≠ a s`. -/
def HasDepartureIndex (n s : Nat) : Prop :=
  (∃ Q : Nat, IsAlignedMultiple (selfBanningRow n) Q) ∧
  ∀ Q : Nat, IsAlignedMultiple (selfBanningRow n) Q →
    (∀ i : Nat, i < s → selfBanningRow n (Q + i) = selfBanningRow n i) ∧
    selfBanningRow n (Q + s) ≠ selfBanningRow n s

/-- Predicted opening-run departure index for `n ≥ 3`. -/
def expectedDeparture (n : Nat) : Nat :=
  if n = 12 then 5
  else if n % 2 = 1 then 2
  else if n % 3 ≠ 0 then 3
  else 4

/-- Helper search for the least positive integer not dividing `n`, bounded by `n + 1`. -/
def leastNonDivisorAux (n : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, fuel + 1 => if d ∣ n then leastNonDivisorAux n (d + 1) fuel else d

/-- Least positive integer not dividing `n` (OEIS A007978) for `n ≥ 1`. -/
def leastNonDivisor (n : Nat) : Nat :=
  leastNonDivisorAux n 1 (n + 1)

/-- Projection of row `n` onto its first `K` symbols `{n, n+1, ..., n+K-1}` (with `0` marking
all larger values `≥ n + K`). -/
def rowProj (n K t : Nat) : Nat :=
  if selfBanningRow n t < n + K then selfBanningRow n t else 0

/-! ### Compared Theorems -/

/-- Main Theorem: exact opening-run departure index for every row `n ≥ 3` of OEIS A398589.
For every aligned periodic multiple `Q` of `selfBanningRow n`, the periodic part replays the
opening run `n, n+1, ...` for exactly `2` terms when `n` is odd, `3` terms when `n` is even
with `3 ∤ n`, `4` terms when `6 ∣ n` and `n ≠ 12`, and `5` terms for the unique sporadic
exception `n = 12`. -/
theorem departure_index_exact (n : Nat) (hn : 3 ≤ n) :
    HasDepartureIndex n (expectedDeparture n) := by
  sorry

/-- Clipped least-nondivisor characterization: for every `n ≥ 3` with `n ≠ 12`, the opening-run
departure index of row `n` equals `min (leastNonDivisor n) 4`. -/
theorem departure_eq_min_leastNonDivisor (n : Nat) (hn : 3 ≤ n) (h12 : n ≠ 12) :
    HasDepartureIndex n (min (leastNonDivisor n) 4) := by
  sorry

/-- Clipped least-nondivisor equivalence: for every `n ≥ 3` with `n ≠ 12`,
`expectedDeparture n = min (leastNonDivisor n) 4`. -/
theorem expectedDeparture_eq_min_leastNonDivisor (n : Nat) (hn : 3 ≤ n) (h12 : n ≠ 12) :
    expectedDeparture n = min (leastNonDivisor n) 4 := by
  sorry

/-- Uniqueness of the departure index whenever it exists. -/
theorem hasDepartureIndex_unique {n s₁ s₂ : Nat}
    (h₁ : HasDepartureIndex n s₁) (h₂ : HasDepartureIndex n s₂) : s₁ = s₂ := by
  sorry

/-- Every value `selfBanningRow n` satisfies the exact self-banning specification `IsSelfBanningRow n`. -/
theorem selfBanningRow_spec (n : Nat) : IsSelfBanningRow n (selfBanningRow n) := by
  sorry

/-- `IsSelfBanningRow n` uniquely determines the sequence. -/
theorem isSelfBanningRow_unique {n : Nat} {a b : Nat → Nat}
    (ha : IsSelfBanningRow n a) (hb : IsSelfBanningRow n b) : a = b := by
  sorry

/-- For every `n` and `0 ≤ s ≤ n`, `selfBanningRow n s = n + s`. -/
theorem opening_run (n s : Nat) (hs : s ≤ n) : selfBanningRow n s = n + s := by
  sorry

/-- Quadratic upper bound: for every `n ≥ 1` and `t ≥ 0`, `selfBanningRow n t ≤ (n + 1) ^ 2`. -/
theorem row_upper_bound (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    selfBanningRow n t ≤ (n + 1) ^ 2 := by
  sorry

/-- Every row `n ≥ 1` is eventually periodic and possesses a least eventual period `L > 0`. -/
theorem eventually_periodic (n : Nat) (hn : 1 ≤ n) :
    ∃ L : Nat, IsLeastEventualPeriod (selfBanningRow n) L := by
  sorry

/-- The least eventual period divides every eventual period. -/
theorem leastEventualPeriod_dvd {a : Nat → Nat} {L P : Nat}
    (hL : IsLeastEventualPeriod a L) (hP : IsEventualPeriod a P) : L ∣ P := by
  sorry

/-- The least eventual period of a sequence is unique. -/
theorem leastEventualPeriod_unique {a : Nat → Nat} {L₁ L₂ : Nat}
    (h₁ : IsLeastEventualPeriod a L₁) (h₂ : IsLeastEventualPeriod a L₂) : L₁ = L₂ := by
  sorry

/-- Every row `n ≥ 1` admits an aligned periodic multiple `Q`. -/
theorem exists_aligned_multiple (n : Nat) (hn : 1 ≤ n) :
    ∃ Q : Nat, IsAlignedMultiple (selfBanningRow n) Q := by
  sorry

/-- The periodic tail `a (Q + s)` is independent of the choice of aligned periodic multiple `Q`. -/
theorem alignedMultiple_eq {a : Nat → Nat} {Q₁ Q₂ : Nat}
    (h₁ : IsAlignedMultiple a Q₁) (h₂ : IsAlignedMultiple a Q₂) (s : Nat) :
    a (Q₁ + s) = a (Q₂ + s) := by
  sorry

/-- Row `n = 1` is purely periodic from `0` with least eventual period `4`. -/
theorem row_one_purely_periodic :
    IsEventualPeriodFrom (selfBanningRow 1) 4 0 ∧ IsLeastEventualPeriod (selfBanningRow 1) 4 := by
  sorry

/-- Row `n = 2` is purely periodic from `0` with least eventual period `36`. -/
theorem row_two_purely_periodic :
    IsEventualPeriodFrom (selfBanningRow 2) 36 0 ∧ IsLeastEventualPeriod (selfBanningRow 2) 36 := by
  sorry

/-- For every `n ≥ 1` and `t ≥ 0`, `selfBanningRow n t = n ↔ (n + 1) ∣ t`. -/
theorem first_symbol_iff (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    selfBanningRow n t = n ↔ (n + 1) ∣ t := by
  sorry

/-- Pure periodicity of the 2-symbol projection `rowProj n 2` with period `(n + 1) ^ 2`. -/
theorem rowProj_two_periodic (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    rowProj n 2 (t + (n + 1) ^ 2) = rowProj n 2 t := by
  sorry

/-- Exact least eventual period of `rowProj n 2` is `(n + 1) ^ 2`. -/
theorem rowProj_two_least_period (n : Nat) (hn : 1 ≤ n) :
    IsLeastEventualPeriod (rowProj n 2) ((n + 1) ^ 2) := by
  sorry

/-- Pure periodicity of the 3-symbol projection `rowProj (2 * h) 3` with period `(2 * h + 1) ^ 2 * (h + 1)`. -/
theorem rowProj_three_periodic (h : Nat) (hh : 1 ≤ h) (t : Nat) :
    rowProj (2 * h) 3 (t + (2 * h + 1) ^ 2 * (h + 1)) = rowProj (2 * h) 3 t := by
  sorry

/-- Exact least eventual period of `rowProj (2 * h) 3` is `(2 * h + 1) ^ 2 * (h + 1)`. -/
theorem rowProj_three_least_period (h : Nat) (hh : 1 ≤ h) :
    IsLeastEventualPeriod (rowProj (2 * h) 3) ((2 * h + 1) ^ 2 * (h + 1)) := by
  sorry

/-- Pure periodicity of the 4-symbol projection `rowProj (6 * k) 4` with period `(6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem rowProj_four_periodic (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    rowProj (6 * k) 4 (t + (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) =
      rowProj (6 * k) 4 t := by
  sorry

/-- Exact least eventual period of `rowProj (6 * k) 4` is `(6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem rowProj_four_least_period (k : Nat) (hk : 1 ≤ k) :
    IsLeastEventualPeriod (rowProj (6 * k) 4)
      ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) := by
  sorry

/-- For every odd `n ≥ 3` and every aligned periodic multiple `Q`, `a_n(Q + 2) ≠ n + 2`. -/
theorem odd_no_third_at_aligned (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + 2) ≠ n + 2 := by
  sorry

/-- For every even `n ≥ 4` with `3 ∤ n` and every aligned periodic multiple `Q`, `a_n(Q + 3) ≠ n + 3`. -/
theorem even_not_div3_no_fourth_at_aligned (n : Nat) (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hndiv3 : n % 3 ≠ 0) (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + 3) ≠ n + 3 := by
  sorry

/-- For every `n = 6 * k` (`k ≥ 1`) and every aligned periodic multiple `Q`, the first four terms replay `6 * k + s`. -/
theorem alignedMultiple_opening_four (k : Nat) (hk : 1 ≤ k) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) (s : Nat) (hs : s < 4) :
    selfBanningRow (6 * k) (Q + s) = 6 * k + s := by
  sorry

/-- Fifth-symbol extinction for `n ≡ 6 mod 12` (`k` odd): `a_{6k}(Q + 4) ≠ 6k + 4` for every aligned multiple `Q`. -/
theorem six_mod_twelve_no_fifth (k : Nat) (hk : 1 ≤ k) (hodd : k % 2 = 1) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) :
    selfBanningRow (6 * k) (Q + 4) ≠ 6 * k + 4 := by
  sorry

/-- Fifth-symbol extinction for all `n = 12 * k` with `k ≥ 3` (`n ≥ 36`): for every aligned
periodic multiple `Q`, `a_{12k}(Q + 4) ≠ 12k + 4`. -/
theorem twelve_k_no_fifth_at_aligned (k : Nat) (hk : 3 ≤ k) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (12 * k)) Q) :
    selfBanningRow (12 * k) (Q + 4) ≠ 12 * k + 4 := by
  sorry

/-- Fifth-symbol extinction at `n = 24`: `a_24(Q + 4) ≠ 28` for every aligned multiple `Q`. -/
theorem twentyfour_no_fifth_at_aligned (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow 24) Q) :
    selfBanningRow 24 (Q + 4) ≠ 28 := by
  sorry

/-- Fifth-symbol recurrence at `n = 12`: `a_12(Q + 4) = 16` for every aligned multiple `Q`. -/
theorem twelve_fifth_at_aligned (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow 12) Q) :
    selfBanningRow 12 (Q + 4) = 16 := by
  sorry

/-- Sixth-symbol extinction at `n = 12`: `a_12(Q + 5) ≠ 17` for every aligned multiple `Q`. -/
theorem twelve_no_sixth_at_aligned (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow 12) Q) :
    selfBanningRow 12 (Q + 5) ≠ 17 := by
  sorry

end SelfBanningRowsOpeningRunDeparture
