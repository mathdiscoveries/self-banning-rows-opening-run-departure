/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Frozen Statement Specification (`Spec`) for `self-banning-rows-opening-run-departure`

Primary definitions for row `n` of OEIS A398589 (self-banning rows) and its opening-run
departure index `s₀(n)`, with zero weakening, zero Mathlib dependencies, and zero `Nat`
subtraction in the banning predicate:

* `IsBanned a t v`: value `v` appears at some earlier index `s < t` within distance `v`,
  i.e., `∃ s < t, t ≤ s + v ∧ a s = v` (equivalently `a s = v` for some `s ∈ [t - v, t - 1] ∩ ℕ`,
  ignoring negative indices).
* `IsSelfBanningRow n a`: for every `t : Nat`, `a t` is the least integer `v ≥ n` with
  `¬ IsBanned a t v` (in particular, `a 0 = n`).
* `selfBanningRow n`: the unique computable sequence satisfying `IsSelfBanningRow n`, built via
  structural recursion on the reverse prefix (`selfBanningRevPrefix`), together with pure-kernel
  proofs `selfBanningRow_spec` and `isSelfBanningRow_unique`.
* `IsEventualPeriodFrom`, `IsEventualPeriod`, `IsLeastEventualPeriod`, `IsAlignedMultiple`:
  exact eventual periodicity, least eventual period `L > 0`, and aligned multiples `Q` with
  `L ∣ Q` and `∀ t ≥ Q, a (t + L) = a t`.
* `HasDepartureIndex n s`: non-vacuous departure-index specification requiring both the existence
  of an aligned periodic multiple `Q` and that for every aligned periodic multiple `Q`,
  `a (Q + i) = a i` for all `i < s` and `a (Q + s) ≠ a s`.
* `expectedDeparture n`: `5` if `n = 12`, else `2` if `n % 2 = 1`, `3` if `n % 3 ≠ 0`, and `4`
  if `6 ∣ n`.
* `leastNonDivisor n`: least integer `d ≥ 1` not dividing `n` (OEIS A007978), together with
  `expectedDeparture_eq_min_leastNonDivisor` showing `expectedDeparture n = min (leastNonDivisor n) 4`
  for every `n ≥ 3` with `n ≠ 12`.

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

/-! ### Spec-level uniqueness and structural lemmas -/

theorem selfBanningRevPrefix_length (n t : Nat) :
    (selfBanningRevPrefix n t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [selfBanningRevPrefix, ih]

theorem selfBanningRevPrefix_getElem (n t j s : Nat) (hj : j < (selfBanningRevPrefix n t).length)
    (hs : s + j + 1 = t) :
    (selfBanningRevPrefix n t)[j] = selfBanningRow n s := by
  induction t generalizing j s with
  | zero => simp [selfBanningRevPrefix] at hj
  | succ t ih =>
    cases j with
    | zero =>
      have hst : s = t := by omega
      subst hst
      simp [selfBanningRevPrefix, selfBanningRow]
    | succ j =>
      have hj' : j < (selfBanningRevPrefix n t).length := by
        simpa [selfBanningRevPrefix] using hj
      simp [selfBanningRevPrefix, ih j s hj' (by omega)]

theorem isBannedRev_eq_true_iff (l : List Nat) (v rem : Nat) :
    isBannedRev l v rem = true ↔ ∃ j : Nat, j < l.length ∧ j < rem ∧ l[j]? = some v := by
  induction l generalizing rem with
  | nil =>
    cases rem <;> simp [isBannedRev]
  | cons x xs ih =>
    cases rem with
    | zero => simp [isBannedRev]
    | succ rem =>
      simp only [isBannedRev, Bool.or_eq_true, beq_iff_eq, ih rem]
      constructor
      · intro h
        rcases h with rfl | ⟨j, hj1, hj2, hget⟩
        · exact ⟨0, by simp, Nat.zero_lt_succ rem, rfl⟩
        · exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, by simpa using hget⟩
      · rintro ⟨j, hj1, hj2, hget⟩
        cases j with
        | zero =>
          left
          simpa using hget
        | succ j =>
          right
          exact ⟨j, by simpa using Nat.lt_of_succ_lt_succ hj1, Nat.lt_of_succ_lt_succ hj2,
            by simpa using hget⟩

theorem isBannedRev_prefix_iff (n t v : Nat) :
    isBannedRev (selfBanningRevPrefix n t) v v = true ↔ IsBanned (selfBanningRow n) t v := by
  rw [isBannedRev_eq_true_iff]
  constructor
  · rintro ⟨j, hj1, hj2, hget⟩
    have hlen : (selfBanningRevPrefix n t).length = t := selfBanningRevPrefix_length n t
    have hjt : j < t := hlen ▸ hj1
    have hval : (selfBanningRevPrefix n t)[j] = v := by
      have h1 : (selfBanningRevPrefix n t)[j]? = some (selfBanningRevPrefix n t)[j] :=
        List.getElem?_eq_getElem hj1
      rw [h1] at hget
      exact Option.some.inj hget
    rw [selfBanningRevPrefix_getElem n t j (t - 1 - j) hj1 (by omega)] at hval
    refine ⟨t - 1 - j, by omega, by omega, hval⟩
  · rintro ⟨s, hst, hdist, hval⟩
    have hlen : (selfBanningRevPrefix n t).length = t := selfBanningRevPrefix_length n t
    let j := t - 1 - s
    have hj1 : j < (selfBanningRevPrefix n t).length := by omega
    have hj2 : j < v := by omega
    refine ⟨j, hj1, hj2, ?_⟩
    rw [List.getElem?_eq_getElem hj1, selfBanningRevPrefix_getElem n t j s hj1 (by omega), hval]

theorem firstUnbannedRev_ge (l : List Nat) (v fuel : Nat) :
    v ≤ firstUnbannedRev l v fuel := by
  induction fuel generalizing v with
  | zero => exact Nat.le_refl v
  | succ fuel ih =>
    unfold firstUnbannedRev
    split
    · exact Nat.le_trans (Nat.le_succ v) (ih (v + 1))
    · exact Nat.le_refl v

theorem firstUnbannedRev_lt_banned (l : List Nat) (v fuel w : Nat)
    (hv : v ≤ w) (hw : w < firstUnbannedRev l v fuel) :
    isBannedRev l w w = true := by
  induction fuel generalizing v with
  | zero =>
    unfold firstUnbannedRev at hw
    omega
  | succ fuel ih =>
    unfold firstUnbannedRev at hw
    split at hw
    · rename_i hban
      by_cases hvw : v = w
      · simpa [hvw] using hban
      · exact ih (v + 1) (by omega) hw
    · omega

theorem firstUnbannedRev_not_banned_of_exists (l : List Nat) (v fuel : Nat)
    (hex : ∃ w : Nat, v ≤ w ∧ w ≤ v + fuel ∧ isBannedRev l w w = false) :
    isBannedRev l (firstUnbannedRev l v fuel) (firstUnbannedRev l v fuel) = false := by
  induction fuel generalizing v with
  | zero =>
    rcases hex with ⟨w, hw1, hw2, hnb⟩
    have hvw : w = v := by omega
    simpa [firstUnbannedRev, hvw] using hnb
  | succ fuel ih =>
    unfold firstUnbannedRev
    split
    · rename_i hban
      apply ih (v + 1)
      rcases hex with ⟨w, hw1, hw2, hnb⟩
      have hne : w ≠ v := by
        intro heq
        rw [heq, hban] at hnb
        cases hnb
      exact ⟨w, by omega, by omega, hnb⟩
    · rename_i hnot
      cases h : isBannedRev l v v with
      | false => rfl
      | true => exact absurd h hnot

theorem mem_of_isBannedRev_eq_true (l : List Nat) (v rem : Nat)
    (h : isBannedRev l v rem = true) : v ∈ l := by
  induction l generalizing rem with
  | nil => cases rem <;> simp [isBannedRev] at h
  | cons x xs ih =>
    cases rem with
    | zero => simp [isBannedRev] at h
    | succ rem =>
      simp only [isBannedRev, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih rem h')

/-- Pigeonhole on `List`: `k + 1` distinct values `v, v + 1, ..., v + k` cannot all appear in a
list of length at most `k`. -/
theorem exists_not_mem_range_aux (k : Nat) :
    ∀ (l : List Nat) (v : Nat), l.length ≤ k → ∃ w : Nat, v ≤ w ∧ w ≤ v + k ∧ w ∉ l := by
  induction k with
  | zero =>
    intro l v hl
    cases l with
    | nil => exact ⟨v, Nat.le_refl v, Nat.le_refl v, by simp⟩
    | cons _ _ => simp at hl
  | succ k ih =>
    intro l v hl
    by_cases hv : v ∈ l
    · have hlen : (l.erase v).length ≤ k := by
        have h1 : (l.erase v).length = l.length - 1 := List.length_erase_of_mem hv
        omega
      obtain ⟨w, hw1, hw2, hwn⟩ := ih (l.erase v) (v + 1) hlen
      refine ⟨w, by omega, by omega, ?_⟩
      intro hmem
      have hne : w ≠ v := by omega
      exact hwn ((List.mem_erase_of_ne hne).2 hmem)
    · exact ⟨v, Nat.le_refl v, by omega, hv⟩

/-- Every value `selfBanningRow n` satisfies the exact self-banning specification `IsSelfBanningRow n`. -/
theorem selfBanningRow_spec (n : Nat) : IsSelfBanningRow n (selfBanningRow n) := by
  intro t
  refine ⟨firstUnbannedRev_ge _ _ _, ?_, ?_⟩
  · rw [← isBannedRev_prefix_iff]
    have hex : ∃ w : Nat, n ≤ w ∧ w ≤ n + t ∧ isBannedRev (selfBanningRevPrefix n t) w w = false := by
      obtain ⟨w, hw1, hw2, hwn⟩ :=
        exists_not_mem_range_aux t (selfBanningRevPrefix n t) n
          (Nat.le_of_eq (selfBanningRevPrefix_length n t))
      refine ⟨w, hw1, hw2, ?_⟩
      cases h : isBannedRev (selfBanningRevPrefix n t) w w with
      | false => rfl
      | true => exact absurd (mem_of_isBannedRev_eq_true _ _ _ h) hwn
    have hfalse := firstUnbannedRev_not_banned_of_exists (selfBanningRevPrefix n t) n t hex
    change isBannedRev (selfBanningRevPrefix n t) (selfBanningRow n t) (selfBanningRow n t) ≠ true
    rw [selfBanningRow, hfalse]
    decide
  · intro v hvn hvt
    rw [← isBannedRev_prefix_iff]
    exact firstUnbannedRev_lt_banned (selfBanningRevPrefix n t) n t v hvn hvt

/-- `IsSelfBanningRow n` uniquely determines the sequence. -/
theorem isSelfBanningRow_unique {n : Nat} {a b : Nat → Nat}
    (ha : IsSelfBanningRow n a) (hb : IsSelfBanningRow n b) : a = b := by
  funext t
  refine Nat.strongRecOn (motive := fun k => a k = b k) t ?_
  intro k ih
  have hban_iff : ∀ v, IsBanned a k v ↔ IsBanned b k v := by
    intro v
    constructor <;> rintro ⟨s, hsk, hdist, hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk) ▸ hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk).symm ▸ hval⟩
  obtain ⟨ha1, ha2, ha3⟩ := ha k
  obtain ⟨hb1, hb2, hb3⟩ := hb k
  rcases Nat.lt_trichotomy (a k) (b k) with hlt | heq | hgt
  · exact False.elim (ha2 ((hban_iff (a k)).2 (hb3 (a k) ha1 hlt)))
  · exact heq
  · exact False.elim (hb2 ((hban_iff (b k)).1 (ha3 (b k) hb1 hgt)))

/-- Uniqueness of the departure index whenever it exists. -/
theorem hasDepartureIndex_unique {n s₁ s₂ : Nat}
    (h₁ : HasDepartureIndex n s₁) (h₂ : HasDepartureIndex n s₂) : s₁ = s₂ := by
  rcases h₁.1 with ⟨Q, hQ⟩
  have ⟨h1a, h1b⟩ := h₁.2 Q hQ
  have ⟨h2a, h2b⟩ := h₂.2 Q hQ
  rcases Nat.lt_trichotomy s₁ s₂ with hlt | heq | hgt
  · exact False.elim (h1b (h2a s₁ hlt))
  · exact heq
  · exact False.elim (h2b (h1a s₂ hgt))

theorem leastNonDivisorAux_ge (n d f : Nat) : d ≤ leastNonDivisorAux n d f := by
  induction f generalizing d with
  | zero => exact Nat.le_refl d
  | succ f ih =>
    unfold leastNonDivisorAux
    split
    · exact Nat.le_trans (Nat.le_succ d) (ih (d + 1))
    · exact Nat.le_refl d

/-- Clipped least-nondivisor equivalence: for every `n ≥ 3` with `n ≠ 12`,
`expectedDeparture n = min (leastNonDivisor n) 4`. -/
theorem expectedDeparture_eq_min_leastNonDivisor (n : Nat) (hn : 3 ≤ n) (h12 : n ≠ 12) :
    expectedDeparture n = min (leastNonDivisor n) 4 := by
  have h1 : 1 ∣ n := Nat.one_dvd n
  have hge3 : n + 1 = (n - 3) + 4 := by omega
  unfold leastNonDivisor expectedDeparture
  simp only [h12, ↓reduceIte]
  rw [hge3]
  change (if n % 2 = 1 then 2 else if n % 3 ≠ 0 then 3 else 4) =
    min (leastNonDivisorAux n 1 ((n - 3) + 4)) 4
  have hstep1 : leastNonDivisorAux n 1 ((n - 3) + 4) = leastNonDivisorAux n 2 ((n - 3) + 3) := by
    simp [leastNonDivisorAux, h1]
  rw [hstep1]
  by_cases h2 : 2 ∣ n
  · have hm2 : ¬ (n % 2 = 1) := by omega
    have hstep2 : leastNonDivisorAux n 2 ((n - 3) + 3) = leastNonDivisorAux n 3 ((n - 3) + 2) := by
      simp [leastNonDivisorAux, h2]
    rw [hstep2]
    simp only [hm2, ↓reduceIte]
    by_cases h3 : 3 ∣ n
    · have hm3 : ¬ (n % 3 ≠ 0) := by omega
      have hstep3 : leastNonDivisorAux n 3 ((n - 3) + 2) = leastNonDivisorAux n 4 ((n - 3) + 1) := by
        simp [leastNonDivisorAux, h3]
      rw [hstep3]
      simp only [hm3, ↓reduceIte]
      have hge4 : 4 ≤ leastNonDivisorAux n 4 ((n - 3) + 1) := leastNonDivisorAux_ge n 4 ((n - 3) + 1)
      omega
    · have hm3 : n % 3 ≠ 0 := by omega
      have hstep3 : leastNonDivisorAux n 3 ((n - 3) + 2) = 3 := by
        simp [leastNonDivisorAux, h3]
      rw [hstep3]
      simp [hm3]
  · have hm2 : n % 2 = 1 := by omega
    have hstep2 : leastNonDivisorAux n 2 ((n - 3) + 3) = 2 := by
      simp [leastNonDivisorAux, h2]
    rw [hstep2]
    simp [hm2]

end SelfBanningRowsOpeningRunDeparture
