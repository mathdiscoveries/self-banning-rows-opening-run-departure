/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs

/-!
# Fourth-Symbol Negative Corridor Theorem (`n = 12 * k`, `k ≥ 3`)

Pure-kernel Lean 4 formalization of Theorem 6.1 (16-regime closed-form fourth-symbol negative
corridor for all `n = 12 * k`, `k ≥ 3`, covering every group `g = R - s` with `1 ≤ s ≤ 30 * k`,
where `R = (12 * k + 1) * (6 * k + 1)`):

* `occ2_12`, `occ3_12`: exact Symbol 2 (`n + 1`) and Symbol 3 (`n + 2`) occupancy predicates
  for `n = 12 * k` (matching `occ2 (2 * k)` and `occ3 (2 * k)`).
* `corridorHit2`, `corridorHit3`, `corridorHit`, `corridorStepV`, `corridorOffsetAux`,
  `corridorCarry`: exact uncapped greedy group sweep and outgoing carry map.
* `fourthCorridorV`, `fourthCorridorPre`: exact 16-regime closed-form offsets and incoming carries.
* `corridor_anchor`: at `s = 30 * k`, `corridorCarry k (R - 30 * k) 1 = 1` and
  `corridorCarry k (R - 30 * k) 2 = 1`, anchoring `pre(R - (30 * k - 1)) = 1` unconditionally.
* `corridor_offset_exact`: exact group sweep equality
  `corridorOffsetAux k ((R - s) * (4 * k + 1)) (fourthCorridorPre k s) i = fourthCorridorV k s i`
  for all `k ≥ 3`, `1 ≤ s ≤ 30 * k`, `i < 4 * k`.
* `corridor_carry_transition`: exact carry propagation
  `corridorCarry k (R - s) (fourthCorridorPre k s) = fourthCorridorPre k (s - 1)`
  for all `k ≥ 3`, `1 ≤ s ≤ 30 * k`.
* `corridor_pre_of_any_start`: for any carry sequence starting in `{1, 2}` at `R - 30 * k`,
  `preSeq (R - s) = fourthCorridorPre k s` for all `1 ≤ s ≤ 30 * k - 1`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib dependencies.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### Exact Symbol 2 and Symbol 3 occupancy predicates (`n = 12 * k`) -/

/-- Symbol 2 (`12 * k + 1`) occupancy at row `q`, residue `r` (`m = 12 * k + 1`). -/
def occ2_12 (k q r : Nat) : Prop :=
  q % (12 * k + 1) < 12 * k ∧ r = 1 + q % (12 * k + 1)

instance instDecidableOcc2_12 (k q r : Nat) : Decidable (occ2_12 k q r) := by
  unfold occ2_12
  infer_instance

/-- Symbol 3 (`12 * k + 2`) occupancy at row `q`, residue `r` (`h = 6 * k`, `h1 = 6 * k + 1`). -/
def occ3_12 (k q r : Nat) : Prop :=
  let m := 12 * k + 1
  let h1 := 6 * k + 1
  let qR := q % (m * h1)
  let b := qR / h1
  let j := qR % h1
  j < 6 * k ∧ r = 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0

instance instDecidableOcc3_12 (k q r : Nat) : Decidable (occ3_12 k q r) := by
  unfold occ3_12
  infer_instance

/-- Symbol 2 hits cell `(q + i, 3 * i + v)` inside a group starting at row `q`. -/
def corridorHit2 (k q i v : Nat) : Prop :=
  occ2_12 k (q + i) (3 * i + v)

instance instDecidableCorridorHit2 (k q i v : Nat) : Decidable (corridorHit2 k q i v) := by
  unfold corridorHit2
  infer_instance

/-- Symbol 3 hits cell `(q + i, 3 * i + v)` inside a group starting at row `q`. -/
def corridorHit3 (k q i v : Nat) : Prop :=
  occ3_12 k (q + i) (3 * i + v)

instance instDecidableCorridorHit3 (k q i v : Nat) : Decidable (corridorHit3 k q i v) := by
  unfold corridorHit3
  infer_instance

/-- Either Symbol 2 or Symbol 3 hits cell `(q + i, 3 * i + v)` inside a group starting at `q`. -/
def corridorHit (k q i v : Nat) : Prop :=
  corridorHit2 k q i v ∨ corridorHit3 k q i v

instance instDecidableCorridorHit (k q i v : Nat) : Decidable (corridorHit k q i v) := by
  unfold corridorHit
  infer_instance

/-- Single-row greedy offset step at row `q + i`: increment past any Symbol 2 / Symbol 3 hit.
Since at most two lower symbols (S2 and S3) occupy any row `q + i`, two checks always find
the least unblocked offset `≥ v`. -/
def corridorStepV (k q i v : Nat) : Nat :=
  let v1 := if corridorHit k q i v then v + 1 else v
  if corridorHit k q i v1 then v1 + 1 else v1

/-- Group sweep offset at local row `i` starting from incoming offset `pre` in group starting at
row `q`. -/
def corridorOffsetAux (k q pre : Nat) : Nat → Nat
  | 0 => corridorStepV k q 0 pre
  | i + 1 => corridorStepV k q (i + 1) (corridorOffsetAux k q pre i)

/-- Outgoing carry from group `g` (starting at row `g * (4 * k + 1)`) given incoming offset `pre`. -/
def corridorCarry (k g pre : Nat) : Nat :=
  max 1 (corridorOffsetAux k (g * (4 * k + 1)) pre (4 * k - 1) - 1)

/-! ### Exact 16-regime closed-form negative corridor functions -/

/-- Exact 16-regime closed-form fourth-symbol offset `v(k, s, i)` in group `R - s`
(`1 ≤ s ≤ 30 * k`, `0 ≤ i < 4 * k`) for all `k ≥ 3`. -/
def fourthCorridorV (k s i : Nat) : Nat :=
  let p := s / 3
  let rho := s % 3
  if rho = 0 then
    if p ≤ 4 * k + 1 then 1
    else if p ≤ 6 * k then if 12 * k + 3 - 2 * p ≤ i then 2 else 1
    else if p ≤ 8 * k + 1 then 2
    else if 12 * k + 1 - p ≤ i then 2 else 1
  else if rho = 1 then
    if p = 0 then 1
    else if p ≤ 2 * k then if 4 * k - 2 * p ≤ i then 2 else 1
    else if p ≤ 4 * k then if 4 * k - p ≤ i then 2 else 1
    else if p ≤ 6 * k + 1 then 1
    else if p ≤ 8 * k + 1 then
      if i < 16 * k + 2 - 2 * p then 1
      else if i < 10 * k - p then 2
      else 3
    else 1
  else
    if p ≤ 2 * k then 1
    else if p ≤ 4 * k then if 8 * k - 2 * p ≤ i then 2 else 1
    else if p ≤ 8 * k then if 8 * k - p ≤ i then 2 else 1
    else if p = 8 * k + 1 then 1
    else if 20 * k + 2 - 2 * p ≤ i then 2 else 1

/-- Exact incoming group offset `pre(R - s)` in the negative corridor (`1 ≤ s ≤ 30 * k`). -/
def fourthCorridorPre (k s : Nat) : Nat :=
  if s % 3 = 0 ∧ 6 * k + 2 ≤ s / 3 ∧ s / 3 ≤ 8 * k + 1 then 2 else 1

/-! ### Uniqueness and universal specification of `corridorStepV` -/

theorem occ2_12_unique {k q r1 r2 : Nat} (h1 : occ2_12 k q r1) (h2 : occ2_12 k q r2) :
    r1 = r2 :=
  h1.2.trans h2.2.symm

theorem occ3_12_unique {k q r1 r2 : Nat} (h1 : occ3_12 k q r1) (h2 : occ3_12 k q r2) :
    r1 = r2 :=
  h1.2.trans h2.2.symm

theorem corridorHit_not_three_consec (k q i v : Nat)
    (h0 : corridorHit k q i v)
    (h1 : corridorHit k q i (v + 1))
    (h2 : corridorHit k q i (v + 2)) : False := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have := occ2_12_unique h0 h1; omega
  · have := occ2_12_unique h0 h1; omega
  · have := occ2_12_unique h0 h2; omega
  · have := occ3_12_unique h1 h2; omega
  · have := occ2_12_unique h1 h2; omega
  · have := occ3_12_unique h0 h2; omega
  · have := occ3_12_unique h0 h1; omega
  · have := occ3_12_unique h0 h1; omega

/-- `corridorStepV k q i v` equals the unique least offset `v' ≥ v` not hit at `(q + i)`. -/
theorem corridorStepV_eq_of_spec (k q i v v' : Nat)
    (hle : v ≤ v')
    (hbefore : ∀ w : Nat, v ≤ w → w < v' → corridorHit k q i w)
    (hfree : ¬ corridorHit k q i v') :
    corridorStepV k q i v = v' := by
  unfold corridorStepV
  by_cases h0 : corridorHit k q i v
  · have hlt1 : v < v' := by
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact absurd h0 hfree
      · exact hlt
    simp only [h0, ↓reduceIte]
    by_cases h1 : corridorHit k q i (v + 1)
    · have hlt2 : v + 1 < v' := by
        by_cases hEq : v + 1 = v'
        · rw [hEq] at h1
          exact absurd h1 hfree
        · omega
      by_cases hEq2 : v + 2 = v'
      · simp only [h1, ↓reduceIte]
        exact hEq2
      · exact False.elim (corridorHit_not_three_consec k q i v h0 h1
          (hbefore (v + 2) (by omega) (by omega)))
    · have hEq : v + 1 = v' := by
        by_cases hEq : v + 1 = v'
        · exact hEq
        · exact absurd (hbefore (v + 1) (by omega) (by omega)) h1
      simp only [h1, ↓reduceIte]
      exact hEq
  · have hEq : v = v' := by
      rcases Nat.eq_or_lt_of_le hle with hEq | hgt
      · exact hEq
      · exact absurd (hbefore v (Nat.le_refl v) hgt) h0
    simp only [h0, ↓reduceIte]
    exact hEq

/-! ### Elementary modular-arithmetic and linear-hit reductions -/

private theorem div_mod_of_eq {x d q r : Nat} (hr : r < d) (heq : x = d * q + r) :
    x / d = q ∧ x % d = r := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  subst heq
  constructor
  · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem add_mod_eq (q a d : Nat) : (q + a) % d = (q % d + a) % d := by
  rw [Nat.add_mod q a d, Nat.add_mod (q % d) a d, Nat.mod_mod]

private theorem mod_add_cases {x a d : Nat} (hx : x < d) (ha : a < d) :
    (x + a < d ∧ (x + a) % d = x + a) ∨
    (d ≤ x + a ∧ (x + a) % d = x + a - d) := by
  by_cases h : x + a < d
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bound_30k_lt_R {k : Nat} (hk : 3 ≤ k) :
    30 * k < (12 * k + 1) * (6 * k + 1) := by
  have h1 : (12 * k + 1) * 3 ≤ (12 * k + 1) * (6 * k + 1) :=
    Nat.mul_le_mul_left (12 * k + 1) (by omega)
  omega

/-- Master modular-parameter lemma for corridor group `g = R - (3 * p + rho)`: reduces
nonlinear `q % m` and `q % R` to three purely linear equations in `(k, p)`. -/
private theorem corridor_params {k p rho u x b Qu Qh Qb : Nat}
    (hk : 3 ≤ k)
    (hs : 3 * p + rho ≤ 30 * k)
    (hQu_le : Qu ≤ 3)
    (hQb_le : Qb ≤ 2)
    (hu_lt : u < 12 * k + 1)
    (hx_lt : x < 6 * k + 1)
    (hb_lt : b < 12 * k + 1)
    (hQu : 2 * p + rho * (4 * k + 1) + u = Qu * (12 * k + 1))
    (hQh : p + rho * (4 * k + 1) + x = Qh * (6 * k + 1))
    (hQb : 2 * p + Qh + b = Qb * (12 * k + 1)) :
    let m := 12 * k + 1
    let h1 := 6 * k + 1
    let c1 := 4 * k + 1
    let R := m * h1
    let q := (R - (3 * p + rho)) * c1
    q % m = u ∧ q % R = b * h1 + x := by
  dsimp only
  let m := 12 * k + 1
  let h1 := 6 * k + 1
  let c1 := 4 * k + 1
  let R := m * h1
  let q := (R - (3 * p + rho)) * c1
  change q % m = u ∧ q % R = b * h1 + x
  have hle_R : 3 * p + rho ≤ R :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt hs (bound_30k_lt_R hk))
  have hq_add : q + (3 * p + rho) * c1 = R * c1 := by
    dsimp only [q]
    rw [← Nat.add_mul, Nat.sub_add_cancel hle_R]
  have h3p_m : (3 * p) * c1 = p * m + 2 * p := by
    have hmul : 3 * p * c1 = p * (3 * c1) := by
      rw [Nat.mul_comm 3 p, Nat.mul_assoc]
    have h3c : 3 * c1 = m + 2 := by dsimp only [c1, m]; omega
    rw [hmul, h3c, Nat.mul_add, Nat.mul_comm p 2]
  have hs_u : (3 * p + rho) * c1 + u = m * (p + Qu) := by
    have hstep : (3 * p + rho) * c1 + u = p * m + (2 * p + rho * c1 + u) := by
      rw [Nat.add_mul, h3p_m]; omega
    rw [hstep, hQu, Nat.mul_comm p m, Nat.mul_comm Qu m, ← Nat.mul_add]
  have hpQu_le : p + Qu ≤ h1 * c1 := by
    have hmul : (6 * k + 1) * 3 ≤ (6 * k + 1) * c1 :=
      Nat.mul_le_mul_left (6 * k + 1) (by dsimp only [c1]; omega)
    change p + Qu ≤ (6 * k + 1) * c1
    omega
  have hq_eq_m : q = m * (h1 * c1 - (p + Qu)) + u := by
    have hsum : m * (h1 * c1 - (p + Qu)) + u + (3 * p + rho) * c1 = m * (h1 * c1) := by
      rw [Nat.add_assoc, Nat.add_comm u, hs_u, ← Nat.mul_add, Nat.sub_add_cancel hpQu_le]
    have hRc : R * c1 = m * (h1 * c1) := by dsimp only [R]; exact Nat.mul_assoc m h1 c1
    omega
  have h3p_h1 : (3 * p) * c1 = 2 * p * h1 + p := by
    have hmul : 3 * p * c1 = p * (3 * c1) := by
      rw [Nat.mul_comm 3 p, Nat.mul_assoc]
    have h3c : 3 * c1 = 2 * h1 + 1 := by dsimp only [c1, h1]; omega
    rw [hmul, h3c, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 2]
  have hs_bx : (3 * p + rho) * c1 + (b * h1 + x) = R * Qb := by
    have hstep1 : (3 * p + rho) * c1 + (b * h1 + x) =
        2 * p * h1 + b * h1 + (p + rho * c1 + x) := by
      rw [Nat.add_mul, h3p_h1]; omega
    rw [hstep1, hQh]
    have hstep2 : 2 * p * h1 + b * h1 + Qh * h1 = (2 * p + Qh + b) * h1 := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [hstep2, hQb]
    dsimp only [R]
    rw [Nat.mul_assoc Qb m h1, Nat.mul_comm Qb (m * h1)]
  have hbx_lt : b * h1 + x < R := by
    have hmul : (b + 1) * h1 ≤ m * h1 := Nat.mul_le_mul_right h1 (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [R]
    omega
  have hq_eq_R : q = R * (c1 - Qb) + (b * h1 + x) := by
    have hsum : R * (c1 - Qb) + (b * h1 + x) + (3 * p + rho) * c1 = R * c1 := by
      rw [Nat.add_assoc, Nat.add_comm (b * h1 + x), hs_bx, ← Nat.mul_add,
        Nat.sub_add_cancel (by dsimp only [c1]; omega)]
    omega
  exact ⟨(div_mod_of_eq hu_lt hq_eq_m).2, (div_mod_of_eq hbx_lt hq_eq_R).2⟩

/-- Exact linear characterization of Symbol 2 hits inside a group (`i < 4 * k`, `1 ≤ v ≤ 3`). -/
private theorem corridorHit2_iff {k q i v u : Nat}
    (hk : 1 ≤ k) (hi : i < 4 * k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (hu : q % (12 * k + 1) = u) :
    corridorHit2 k q i v ↔ 2 * i + v = u + 1 := by
  have hu_lt : u < 12 * k + 1 := by
    rw [← hu]
    exact Nat.mod_lt q (by omega)
  have hmod : (q + i) % (12 * k + 1) = (u + i) % (12 * k + 1) := by
    rw [add_mod_eq, hu]
  unfold corridorHit2 occ2_12
  rw [hmod]
  constructor
  · rintro ⟨_, hr⟩
    rcases mod_add_cases hu_lt (by omega : i < 12 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
  · intro heq
    have hlt : u + i < 12 * k + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Exact linear characterization of Symbol 3 hits inside a group (`i < 4 * k`, `1 ≤ v ≤ 3`). -/
private theorem corridorHit3_iff {k q i v b x : Nat}
    (hi : i < 4 * k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (hb : b < 12 * k + 1) (hx : x < 6 * k + 1)
    (hqR : q % ((12 * k + 1) * (6 * k + 1)) = b * (6 * k + 1) + x) :
    corridorHit3 k q i v ↔
      x + i < 6 * k ∧
      i + v = 1 + 2 * x + if b % 2 = 0 ∧ b ≤ 2 * (x + i) then 1 else 0 := by
  let m := 12 * k + 1
  let h1 := 6 * k + 1
  let R := m * h1
  have h_eq_of_lt : x + i < 6 * k →
      (q + i) % R / h1 = b ∧ (q + i) % R % h1 = x + i := by
    intro hxi
    have hbx_lt : b * h1 + (x + i) < R := by
      have hmul : (b + 1) * h1 ≤ m * h1 := Nat.mul_le_mul_right h1 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [R]
      omega
    have hmodR : (q + i) % R = h1 * b + (x + i) := by
      rw [add_mod_eq, hqR, Nat.add_assoc, Nat.mod_eq_of_lt hbx_lt, Nat.mul_comm b h1]
    exact div_mod_of_eq (by dsimp only [h1]; omega) hmodR
  constructor
  · intro h
    by_cases hxi : x + i < 6 * k
    · obtain ⟨hb_eq, hj_eq⟩ := h_eq_of_lt hxi
      unfold corridorHit3 occ3_12 at h
      dsimp only at h
      change (q + i) % R % h1 < 6 * k ∧
        3 * i + v = 1 + 2 * ((q + i) % R % h1) +
          if (q + i) % R / h1 % 2 = 0 ∧ (q + i) % R / h1 ≤ 2 * ((q + i) % R % h1) then 1 else 0
        at h
      rw [hb_eq, hj_eq] at h
      exact ⟨hxi, by omega⟩
    · exfalso
      unfold corridorHit3 occ3_12 at h
      dsimp only at h
      have hdvd : h1 ∣ R := Nat.dvd_mul_left h1 m
      have hqh1 : q % h1 = x := by
        rw [← Nat.mod_mod_of_dvd q hdvd, hqR, Nat.mul_comm b h1, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hx]
      have hj_eq : (q + i) % R % h1 = (x + i) % h1 := by
        rw [Nat.mod_mod_of_dvd (q + i) hdvd, add_mod_eq, hqh1]
      rcases h with ⟨hj_lt, hr⟩
      change (q + i) % R % h1 < 6 * k at hj_lt
      change 3 * i + v = 1 + 2 * ((q + i) % R % h1) +
        if (q + i) % R / h1 % 2 = 0 ∧ (q + i) % R / h1 ≤ 2 * ((q + i) % R % h1) then 1 else 0
        at hr
      rw [hj_eq] at hj_lt hr
      rcases mod_add_cases hx (by dsimp only [h1]; omega : i < h1) with ⟨_, heq⟩ | ⟨_, heq⟩
      · rw [heq] at hj_lt; omega
      · rw [heq] at hr; split at hr <;> omega
  · rintro ⟨hxi, heq⟩
    obtain ⟨hb_eq, hj_eq⟩ := h_eq_of_lt hxi
    unfold corridorHit3 occ3_12
    dsimp only
    change (q + i) % R % h1 < 6 * k ∧
      3 * i + v = 1 + 2 * ((q + i) % R % h1) +
        if (q + i) % R / h1 % 2 = 0 ∧ (q + i) % R / h1 ≤ 2 * ((q + i) % R % h1) then 1 else 0
    rw [hb_eq, hj_eq]
    exact ⟨hxi, by omega⟩

/-- Linearized hit predicate for `(i, v)` given group residues `(u, x, b)`. -/
private def linHit (k u x b i v : Nat) : Prop :=
  2 * i + v = u + 1 ∨
  (x + i < 6 * k ∧ i + v = 1 + 2 * x + if b % 2 = 0 ∧ b ≤ 2 * (x + i) then 1 else 0)

private theorem corridorHit_iff_linHit {k q i v u x b : Nat}
    (hk : 1 ≤ k) (hi : i < 4 * k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (hb : b < 12 * k + 1) (hx : x < 6 * k + 1)
    (hu : q % (12 * k + 1) = u)
    (hqR : q % ((12 * k + 1) * (6 * k + 1)) = b * (6 * k + 1) + x) :
    corridorHit k q i v ↔ linHit k u x b i v := by
  unfold corridorHit linHit
  rw [corridorHit2_iff hk hi hv1 hv3 hu, corridorHit3_iff hi hv1 hv3 hb hx hqR]

/-! ### Reusable group-sweep lemmas (0, 1, or 2 jumps) -/

private theorem corridorOffsetAux_noJump {k q v : Nat}
    (hnone : ∀ i : Nat, i < 4 * k → ¬ corridorHit k q i v) :
    ∀ i : Nat, i < 4 * k → corridorOffsetAux k q v i = v := by
  intro i hi
  induction i with
  | zero =>
    unfold corridorOffsetAux corridorStepV
    simp [hnone 0 hi]
  | succ i ih =>
    unfold corridorOffsetAux
    rw [ih (by omega)]
    unfold corridorStepV
    simp [hnone (i + 1) hi]

private theorem corridorOffsetAux_singleJump {k q v j : Nat}
    (hbefore : ∀ i : Nat, i < j → ¬ corridorHit k q i v)
    (hat : corridorHit k q j v)
    (hafter : ∀ i : Nat, j ≤ i → i < 4 * k → ¬ corridorHit k q i (v + 1)) :
    ∀ i : Nat, i < 4 * k → corridorOffsetAux k q v i = if j ≤ i then v + 1 else v := by
  intro i hi
  induction i with
  | zero =>
    unfold corridorOffsetAux corridorStepV
    by_cases hj0 : j = 0
    · subst hj0
      simp [hat, hafter 0 (Nat.le_refl 0) hi]
    · have hlt : 0 < j := by omega
      have hle : ¬ (j ≤ 0) := by omega
      simp [hbefore 0 hlt, hle]
  | succ i ih =>
    unfold corridorOffsetAux
    rw [ih (by omega)]
    unfold corridorStepV
    by_cases hji : j ≤ i
    · have hji' : j ≤ i + 1 := by omega
      simp [hji, hji', hafter (i + 1) hji' hi]
    · by_cases hj1 : j = i + 1
      · subst hj1
        simp [hji, hat, hafter (i + 1) (Nat.le_refl _) hi]
      · have hlt : i + 1 < j := by omega
        have hle' : ¬ (j ≤ i + 1) := by omega
        simp [hji, hle', hbefore (i + 1) hlt]

private theorem corridorOffsetAux_doubleJump {k q j1 j2 : Nat}
    (hj12 : j1 ≤ j2)
    (h1 : ∀ i : Nat, i < j1 → ¬ corridorHit k q i 1)
    (hat1 : corridorHit k q j1 1)
    (h2 : ∀ i : Nat, j1 ≤ i → i < j2 → ¬ corridorHit k q i 2)
    (hat2 : corridorHit k q j2 2)
    (h3 : ∀ i : Nat, j2 ≤ i → i < 4 * k → ¬ corridorHit k q i 3) :
    ∀ i : Nat, i < 4 * k →
      corridorOffsetAux k q 1 i = if i < j1 then 1 else if i < j2 then 2 else 3 := by
  intro i hi
  induction i with
  | zero =>
    unfold corridorOffsetAux corridorStepV
    by_cases hj1 : 0 < j1
    · simp [hj1, h1 0 hj1]
    · have h01 : j1 = 0 := by omega
      subst h01
      by_cases hj2 : 0 < j2
      · simp [hj2, hat1, h2 0 (Nat.le_refl 0) hj2]
      · have h02 : j2 = 0 := by omega
        subst h02
        simp [hat1, hat2]
  | succ i ih =>
    unfold corridorOffsetAux
    rw [ih (by omega)]
    unfold corridorStepV
    by_cases hi1 : i < j1
    · by_cases hi1' : i + 1 < j1
      · simp [hi1, hi1', h1 (i + 1) hi1']
      · have heq1 : j1 = i + 1 := by omega
        subst heq1
        by_cases hi2' : i + 1 < j2
        · simp [hi1, hi1', hi2', hat1, h2 (i + 1) (Nat.le_refl _) hi2']
        · have heq2 : j2 = i + 1 := by omega
          subst heq2
          simp [hi1, hi1', hat1, hat2]
    · have hi1' : ¬ (i + 1 < j1) := by omega
      by_cases hi2 : i < j2
      · by_cases hi2' : i + 1 < j2
        · simp [hi1, hi1', hi2, hi2', h2 (i + 1) (by omega) hi2']
        · have heq2 : j2 = i + 1 := by omega
          subst heq2
          simp [hi1, hi1', hi2, hi2', hat2, h3 (i + 1) (Nat.le_refl _) hi]
      · have hi2' : ¬ (i + 1 < j2) := by omega
        simp [hi1, hi1', hi2, hi2', h3 (i + 1) (by omega) hi]

private theorem corridor_noJump_of_linHit {k q v u x b : Nat}
    (hu : q % (12 * k + 1) = u)
    (hqR : q % ((12 * k + 1) * (6 * k + 1)) = b * (6 * k + 1) + x)
    (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (hb : b < 12 * k + 1) (hx : x < 6 * k + 1)
    (hnone : ∀ i : Nat, i < 4 * k → ¬ linHit k u x b i v) :
    ∀ i : Nat, i < 4 * k → corridorOffsetAux k q v i = v := by
  refine corridorOffsetAux_noJump ?_
  intro i hi
  rw [corridorHit_iff_linHit hk hi hv1 hv3 hb hx hu hqR]
  exact hnone i hi

private theorem corridor_singleJump_of_linHit {k q v j u x b : Nat}
    (hu : q % (12 * k + 1) = u)
    (hqR : q % ((12 * k + 1) * (6 * k + 1)) = b * (6 * k + 1) + x)
    (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hj : j < 4 * k)
    (hb : b < 12 * k + 1) (hx : x < 6 * k + 1)
    (hbefore : ∀ i : Nat, i < j → ¬ linHit k u x b i v)
    (hat : linHit k u x b j v)
    (hafter : ∀ i : Nat, j ≤ i → i < 4 * k → ¬ linHit k u x b i (v + 1)) :
    ∀ i : Nat, i < 4 * k → corridorOffsetAux k q v i = if j ≤ i then v + 1 else v := by
  refine corridorOffsetAux_singleJump ?_ ?_ ?_
  · intro i hi
    rw [corridorHit_iff_linHit hk (by omega) hv1 (by omega) hb hx hu hqR]
    exact hbefore i hi
  · rw [corridorHit_iff_linHit hk hj hv1 (by omega) hb hx hu hqR]
    exact hat
  · intro i hji hi
    rw [corridorHit_iff_linHit hk hi (by omega) (by omega) hb hx hu hqR]
    exact hafter i hji hi

private theorem corridor_doubleJump_of_linHit {k q j1 j2 u x b : Nat}
    (hu : q % (12 * k + 1) = u)
    (hqR : q % ((12 * k + 1) * (6 * k + 1)) = b * (6 * k + 1) + x)
    (hk : 1 ≤ k) (hj12 : j1 ≤ j2) (hj2 : j2 < 4 * k)
    (hb : b < 12 * k + 1) (hx : x < 6 * k + 1)
    (h1 : ∀ i : Nat, i < j1 → ¬ linHit k u x b i 1)
    (hat1 : linHit k u x b j1 1)
    (h2 : ∀ i : Nat, j1 ≤ i → i < j2 → ¬ linHit k u x b i 2)
    (hat2 : linHit k u x b j2 2)
    (h3 : ∀ i : Nat, j2 ≤ i → i < 4 * k → ¬ linHit k u x b i 3) :
    ∀ i : Nat, i < 4 * k →
      corridorOffsetAux k q 1 i = if i < j1 then 1 else if i < j2 then 2 else 3 := by
  refine corridorOffsetAux_doubleJump hj12 ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [corridorHit_iff_linHit hk (by omega) (by omega) (by omega) hb hx hu hqR]
    exact h1 i hi
  · rw [corridorHit_iff_linHit hk (by omega) (by omega) (by omega) hb hx hu hqR]
    exact hat1
  · intro i hi1 hi2
    rw [corridorHit_iff_linHit hk (by omega) (by omega) (by omega) hb hx hu hqR]
    exact h2 i hi1 hi2
  · rw [corridorHit_iff_linHit hk hj2 (by omega) (by omega) hb hx hu hqR]
    exact hat2
  · intro i hi2 hi
    rw [corridorHit_iff_linHit hk hi (by omega) (by omega) hb hx hu hqR]
    exact h3 i hi2 hi

/-! ### Piecewise-linear verification of all 16 corridor regimes (`k ≥ 3`) -/

private theorem corridor_offset_rho0 {k p i : Nat}
    (hk : 3 ≤ k) (hp1 : 1 ≤ p) (hp2 : p ≤ 10 * k) (hi : i < 4 * k) :
    corridorOffsetAux k (((12 * k + 1) * (6 * k + 1) - (3 * p)) * (4 * k + 1))
      (fourthCorridorPre k (3 * p)) i = fourthCorridorV k (3 * p) i := by
  have hdiv : (3 * p) / 3 = p := by omega
  have hmod : (3 * p) % 3 = 0 := by omega
  have hpre : fourthCorridorPre k (3 * p) = if 6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1 then 2 else 1 := by
    unfold fourthCorridorPre
    simp [hdiv, hmod]
  have hV : fourthCorridorV k (3 * p) i =
      if p ≤ 4 * k + 1 then 1
      else if p ≤ 6 * k then if 12 * k + 3 - 2 * p ≤ i then 2 else 1
      else if p ≤ 8 * k + 1 then 2
      else if 12 * k + 1 - p ≤ i then 2 else 1 := by
    unfold fourthCorridorV
    simp [hdiv, hmod]
  rw [hpre, hV]
  by_cases h1 : p ≤ 4 * k + 1
  · -- Regime rho=0, 1 <= p <= 4k+1: Qu=1, Qh=1, Qb=1, pre=1, no jump
    have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 0)
      (u := 12 * k + 1 - 2 * p) (x := 6 * k + 1 - p) (b := 12 * k - 2 * p)
      (Qu := 1) (Qh := 1) (Qb := 1)
      hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [Nat.add_zero] at hu hqR
    have hif1 : ¬ (6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1) := by omega
    rw [ite_eq_right hif1, ite_eq_left h1]
    exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
      i hi
  · by_cases h2 : p ≤ 6 * k
    · -- Regime rho=0, 4k+2 <= p <= 6k: Qu=1, Qh=1, Qb=1, pre=1, S3 jump at j = 12k+3-2p
      have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 0)
        (u := 12 * k + 1 - 2 * p) (x := 6 * k + 1 - p) (b := 12 * k - 2 * p)
        (Qu := 1) (Qh := 1) (Qb := 1)
        hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [Nat.add_zero] at hu hqR
      have hif1 : ¬ (6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1) := by omega
      rw [ite_eq_right hif1, ite_eq_right h1, ite_eq_left h2]
      exact corridor_singleJump_of_linHit (j := 12 * k + 3 - 2 * p) hu hqR
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
        (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        i hi
    · by_cases h3 : p = 6 * k + 1
      · -- Regime rho=0, p = 6k+1: Qu=2, Qh=1, Qb=2, pre=1, S3 jump at j = 0
        have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 0)
          (u := 12 * k) (x := 0) (b := 12 * k - 1)
          (Qu := 2) (Qh := 1) (Qb := 2)
          hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        rw [Nat.add_zero] at hu hqR
        have hif1 : ¬ (6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1) := by omega
        have hle8 : p ≤ 8 * k + 1 := by omega
        rw [ite_eq_right hif1, ite_eq_right h1, ite_eq_right h2, ite_eq_left hle8]
        have hres := corridor_singleJump_of_linHit (v := 1) (j := 0) hu hqR
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by intro j hj; omega)
          (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
          (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
          i hi
        simpa using hres
      · by_cases h4 : p ≤ 8 * k + 1
        · -- Regime rho=0, 6k+2 <= p <= 8k+1: Qu=2, Qh=2, Qb=2, pre=2, no jump
          have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 0)
            (u := 24 * k + 2 - 2 * p) (x := 12 * k + 2 - p) (b := 24 * k - 2 * p)
            (Qu := 2) (Qh := 2) (Qb := 2)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [Nat.add_zero] at hu hqR
          have hif1 : 6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1 := by omega
          rw [ite_eq_left hif1, ite_eq_right h1, ite_eq_right h2, ite_eq_left h4]
          exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
            (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi
        · -- Regime rho=0, 8k+2 <= p <= 10k: Qu=2, Qh=2, Qb=2, pre=1, S2 jump at j = 12k+1-p
          have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 0)
            (u := 24 * k + 2 - 2 * p) (x := 12 * k + 2 - p) (b := 24 * k - 2 * p)
            (Qu := 2) (Qh := 2) (Qb := 2)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [Nat.add_zero] at hu hqR
          have hif1 : ¬ (6 * k + 2 ≤ p ∧ p ≤ 8 * k + 1) := by omega
          rw [ite_eq_right hif1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
          exact corridor_singleJump_of_linHit (j := 12 * k + 1 - p) hu hqR
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            (by unfold linHit; left; omega)
            (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi

private theorem corridor_offset_rho1 {k p i : Nat}
    (hk : 3 ≤ k) (hp2 : p ≤ 10 * k - 1) (hi : i < 4 * k) :
    corridorOffsetAux k (((12 * k + 1) * (6 * k + 1) - (3 * p + 1)) * (4 * k + 1))
      (fourthCorridorPre k (3 * p + 1)) i = fourthCorridorV k (3 * p + 1) i := by
  have hdiv : (3 * p + 1) / 3 = p := by omega
  have hmod : (3 * p + 1) % 3 = 1 := by omega
  have hpre : fourthCorridorPre k (3 * p + 1) = 1 := by
    unfold fourthCorridorPre
    simp [hmod]
  have hV : fourthCorridorV k (3 * p + 1) i =
      if p = 0 then 1
      else if p ≤ 2 * k then if 4 * k - 2 * p ≤ i then 2 else 1
      else if p ≤ 4 * k then if 4 * k - p ≤ i then 2 else 1
      else if p ≤ 6 * k + 1 then 1
      else if p ≤ 8 * k + 1 then
        if i < 16 * k + 2 - 2 * p then 1
        else if i < 10 * k - p then 2
        else 3
      else 1 := by
    unfold fourthCorridorV
    simp [hdiv, hmod]
  rw [hpre, hV]
  by_cases h0 : p = 0
  · -- Regime rho=1, p = 0: Qu=1, Qh=1, Qb=1, no jump
    have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
      (u := 8 * k) (x := 2 * k) (b := 12 * k)
      (Qu := 1) (Qh := 1) (Qb := 1)
      hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [ite_eq_left h0]
    exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
      i hi
  · by_cases h1 : p ≤ 2 * k
    · -- Regime rho=1, 1 <= p <= 2k: Qu=1, Qh=1, Qb=1, S3 jump at j = 4k-2p
      have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
        (u := 8 * k - 2 * p) (x := 2 * k - p) (b := 12 * k - 2 * p)
        (Qu := 1) (Qh := 1) (Qb := 1)
        hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [ite_eq_right h0, ite_eq_left h1]
      exact corridor_singleJump_of_linHit (j := 4 * k - 2 * p) hu hqR
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
        (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        i hi
    · by_cases h2 : p ≤ 4 * k
      · -- Regime rho=1, 2k+1 <= p <= 4k: Qu=1, Qh=2, Qb=1, S2 jump at j = 4k-p
        have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
          (u := 8 * k - 2 * p) (x := 8 * k + 1 - p) (b := 12 * k - 1 - 2 * p)
          (Qu := 1) (Qh := 2) (Qb := 1)
          hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
        exact corridor_singleJump_of_linHit (j := 4 * k - p) hu hqR
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
          (by unfold linHit; left; omega)
          (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
          i hi
      · by_cases h3 : p ≤ 6 * k + 1
        · -- Regime rho=1, 4k+1 <= p <= 6k+1: Qu=2, Qh=2, Qb in {1, 2}, no jump
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          by_cases h3a : p ≤ 6 * k - 1
          · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
              (u := 20 * k + 1 - 2 * p) (x := 8 * k + 1 - p) (b := 12 * k - 1 - 2 * p)
              (Qu := 2) (Qh := 2) (Qb := 1)
              hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
              (by omega) (by omega)
              (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              i hi
          · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
              (u := 20 * k + 1 - 2 * p) (x := 8 * k + 1 - p) (b := 24 * k - 2 * p)
              (Qu := 2) (Qh := 2) (Qb := 2)
              hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
              (by omega) (by omega)
              (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              i hi
        · by_cases h4 : p ≤ 8 * k + 1
          · -- Regime rho=1, 6k+2 <= p <= 8k+1: Qu=2, Qh=2, Qb=2, double jump (S3 at 16k+2-2p, S2 at 10k-p)
            have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
              (u := 20 * k + 1 - 2 * p) (x := 8 * k + 1 - p) (b := 24 * k - 2 * p)
              (Qu := 2) (Qh := 2) (Qb := 2)
              hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            exact corridor_doubleJump_of_linHit (j1 := 16 * k + 2 - 2 * p) (j2 := 10 * k - p) hu hqR
              (by omega) (by omega) (by omega) (by omega) (by omega)
              (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
              (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              (by unfold linHit; left; omega)
              (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              i hi
          · -- Regime rho=1, 8k+2 <= p <= 10k-1: Qu=2, Qh=3, Qb=2, no jump
            have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 1)
              (u := 20 * k + 1 - 2 * p) (x := 14 * k + 2 - p) (b := 24 * k - 1 - 2 * p)
              (Qu := 2) (Qh := 3) (Qb := 2)
              hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega)
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
              (by omega) (by omega)
              (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
              i hi

private theorem corridor_offset_rho2 {k p i : Nat}
    (hk : 3 ≤ k) (hp2 : p ≤ 10 * k - 1) (hi : i < 4 * k) :
    corridorOffsetAux k (((12 * k + 1) * (6 * k + 1) - (3 * p + 2)) * (4 * k + 1))
      (fourthCorridorPre k (3 * p + 2)) i = fourthCorridorV k (3 * p + 2) i := by
  have hdiv : (3 * p + 2) / 3 = p := by omega
  have hmod : (3 * p + 2) % 3 = 2 := by omega
  have hpre : fourthCorridorPre k (3 * p + 2) = 1 := by
    unfold fourthCorridorPre
    simp [hmod]
  have hV : fourthCorridorV k (3 * p + 2) i =
      if p ≤ 2 * k then 1
      else if p ≤ 4 * k then if 8 * k - 2 * p ≤ i then 2 else 1
      else if p ≤ 8 * k then if 8 * k - p ≤ i then 2 else 1
      else if p = 8 * k + 1 then 1
      else if 20 * k + 2 - 2 * p ≤ i then 2 else 1 := by
    unfold fourthCorridorV
    simp [hdiv, hmod]
  rw [hpre, hV]
  by_cases h1 : p ≤ 2 * k
  · -- Regime rho=2, 0 <= p <= 2k: no jump (Qu=1 for p < 2k, Qu=2 for p = 2k)
    rw [ite_eq_left h1]
    by_cases h1a : p < 2 * k
    · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
        (u := 4 * k - 1 - 2 * p) (x := 4 * k - p) (b := 12 * k - 1 - 2 * p)
        (Qu := 1) (Qh := 2) (Qb := 1)
        hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        i hi
    · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
        (u := 12 * k) (x := 2 * k) (b := 8 * k - 1)
        (Qu := 2) (Qh := 2) (Qb := 1)
        hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        i hi
  · by_cases h2 : p ≤ 4 * k
    · -- Regime rho=2, 2k+1 <= p <= 4k: Qu=2, Qh=2, Qb=1, S3 jump at j = 8k-2p
      have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
        (u := 16 * k - 2 * p) (x := 4 * k - p) (b := 12 * k - 1 - 2 * p)
        (Qu := 2) (Qh := 2) (Qb := 1)
        hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [ite_eq_right h1, ite_eq_left h2]
      exact corridor_singleJump_of_linHit (j := 8 * k - 2 * p) hu hqR
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
        (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
        i hi
    · by_cases h3 : p ≤ 8 * k
      · -- Regime rho=2, 4k+1 <= p <= 8k: Qu=2, Qh=3, Qb in {1, 2}, S2 jump at j = 8k-p
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        by_cases h3a : p ≤ 6 * k - 1
        · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
            (u := 16 * k - 2 * p) (x := 10 * k + 1 - p) (b := 12 * k - 2 - 2 * p)
            (Qu := 2) (Qh := 3) (Qb := 1)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          exact corridor_singleJump_of_linHit (j := 8 * k - p) hu hqR
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            (by unfold linHit; left; omega)
            (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi
        · have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
            (u := 16 * k - 2 * p) (x := 10 * k + 1 - p) (b := 24 * k - 1 - 2 * p)
            (Qu := 2) (Qh := 3) (Qb := 2)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          exact corridor_singleJump_of_linHit (j := 8 * k - p) hu hqR
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            (by unfold linHit; left; omega)
            (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi
      · by_cases h4 : p = 8 * k + 1
        · -- Regime rho=2, p = 8k+1: Qu=3, Qh=3, Qb=2, no jump
          have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
            (u := 12 * k - 1) (x := 2 * k) (b := 8 * k - 3)
            (Qu := 3) (Qh := 3) (Qb := 2)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          exact corridor_noJump_of_linHit hu hqR (by omega) (by omega) (by omega)
            (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi
        · -- Regime rho=2, 8k+2 <= p <= 10k-1: Qu=3, Qh=3, Qb=2, S3 jump at j = 20k+2-2p
          have ⟨hu, hqR⟩ := corridor_params (k := k) (p := p) (rho := 2)
            (u := 28 * k + 1 - 2 * p) (x := 10 * k + 1 - p) (b := 24 * k - 1 - 2 * p)
            (Qu := 3) (Qh := 3) (Qb := 2)
            hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          exact corridor_singleJump_of_linHit (j := 20 * k + 2 - 2 * p) hu hqR
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            (by unfold linHit; right; refine ⟨by omega, ?_⟩; split <;> omega)
            (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
            i hi

/-! ### Main theorems (Theorem 6.1) -/

/-- Exact 16-regime closed-form offset formula across the entire negative corridor `1 ≤ s ≤ 30 * k`. -/
theorem corridor_offset_exact (k s i : Nat) (hk : 3 ≤ k) (hs1 : 1 ≤ s) (hs2 : s ≤ 30 * k)
    (hi : i < 4 * k) :
    corridorOffsetAux k (((12 * k + 1) * (6 * k + 1) - s) * (4 * k + 1))
      (fourthCorridorPre k s) i = fourthCorridorV k s i := by
  let p := s / 3
  have hmod_lt : s % 3 < 3 := Nat.mod_lt s (by omega)
  by_cases hr0 : s % 3 = 0
  · have hs_eq : s = 3 * p := by dsimp only [p]; omega
    rw [hs_eq]
    exact corridor_offset_rho0 hk (by dsimp only [p]; omega) (by dsimp only [p]; omega) hi
  · by_cases hr1 : s % 3 = 1
    · have hs_eq : s = 3 * p + 1 := by dsimp only [p]; omega
      rw [hs_eq]
      exact corridor_offset_rho1 hk (by dsimp only [p]; omega) hi
    · have hs_eq : s = 3 * p + 2 := by dsimp only [p]; omega
      rw [hs_eq]
      exact corridor_offset_rho2 hk (by dsimp only [p]; omega) hi

/-- Anchor group `s = 30 * k`: outgoing carry is `1` for BOTH incoming offsets `1` and `2`,
decoupling the negative corridor from all earlier groups. -/
theorem corridor_anchor (k : Nat) (hk : 3 ≤ k) :
    corridorCarry k ((12 * k + 1) * (6 * k + 1) - 30 * k) 1 = 1 ∧
    corridorCarry k ((12 * k + 1) * (6 * k + 1) - 30 * k) 2 = 1 := by
  have ⟨hu, hqR⟩ := corridor_params (k := k) (p := 10 * k) (rho := 0)
    (u := 4 * k + 2) (x := 2 * k + 2) (b := 4 * k)
    (Qu := 2) (Qh := 2) (Qb := 2)
    hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have h30 : 3 * (10 * k) + 0 = 30 * k := by omega
  rw [h30] at hu hqR
  constructor
  · unfold corridorCarry
    have h1 := corridor_singleJump_of_linHit (v := 1) (j := 2 * k + 1) hu hqR
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
      (by unfold linHit; left; omega)
      (by intro j hj1 hj2 hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
      (4 * k - 1) (by omega)
    rw [h1]
    split <;> omega
  · unfold corridorCarry
    have h2 := corridor_noJump_of_linHit (v := 2) hu hqR
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro j hj hlin; unfold linHit at hlin; rcases hlin with h | ⟨_, h⟩; omega; split at h <;> omega)
      (4 * k - 1) (by omega)
    rw [h2]
    omega

/-- Boundary value of `fourthCorridorPre` immediately after the anchor `s = 30 * k`. -/
theorem fourthCorridorPre_30k_sub_one (k : Nat) (hk : 3 ≤ k) :
    fourthCorridorPre k (30 * k - 1) = 1 := by
  unfold fourthCorridorPre
  have hmod : (30 * k - 1) % 3 = 2 := by omega
  simp [hmod]

/-- Exact carry transition across every group `R - s` (`1 ≤ s ≤ 30 * k`) in the negative corridor. -/
theorem corridor_carry_transition (k s : Nat) (hk : 3 ≤ k) (hs1 : 1 ≤ s) (hs2 : s ≤ 30 * k) :
    corridorCarry k ((12 * k + 1) * (6 * k + 1) - s) (fourthCorridorPre k s) =
      fourthCorridorPre k (s - 1) := by
  unfold corridorCarry
  rw [corridor_offset_exact k s (4 * k - 1) hk hs1 hs2 (by omega)]
  unfold fourthCorridorV fourthCorridorPre
  dsimp only
  have hmod_lt : s % 3 < 3 := Nat.mod_lt s (by omega)
  by_cases hr0 : s % 3 = 0
  · have hm1 : (s - 1) % 3 = 2 := by omega
    rw [ite_eq_left hr0]
    have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
    rw [ite_eq_right hne]
    split
    · omega
    · split
      · split <;> omega
      · split
        · omega
        · split <;> omega
  · by_cases hr1 : s % 3 = 1
    · have hm1 : (s - 1) % 3 = 0 := by omega
      have hd1 : (s - 1) / 3 = s / 3 := by omega
      rw [ite_eq_right hr0, ite_eq_left hr1]
      by_cases hp0 : s / 3 = 0
      · rw [ite_eq_left hp0]
        have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
        rw [ite_eq_right hne]
        omega
      · by_cases hp1 : s / 3 ≤ 2 * k
        · rw [ite_eq_right hp0, ite_eq_left hp1]
          have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
          rw [ite_eq_right hne]
          split <;> omega
        · by_cases hp2 : s / 3 ≤ 4 * k
          · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_left hp2]
            have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
            rw [ite_eq_right hne]
            split <;> omega
          · by_cases hp3 : s / 3 ≤ 6 * k + 1
            · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_left hp3]
              have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
              rw [ite_eq_right hne]
              omega
            · by_cases hp4 : s / 3 ≤ 8 * k + 1
              · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hp3, ite_eq_left hp4]
                have hcond : (s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1 := by omega
                rw [ite_eq_left hcond]
                split
                · omega
                · split <;> omega
              · rw [ite_eq_right hp0, ite_eq_right hp1, ite_eq_right hp2, ite_eq_right hp3, ite_eq_right hp4]
                have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
                rw [ite_eq_right hne]
                omega
    · have hm1 : (s - 1) % 3 = 1 := by omega
      rw [ite_eq_right hr0, ite_eq_right hr1]
      have hne : ¬ ((s - 1) % 3 = 0 ∧ 6 * k + 2 ≤ (s - 1) / 3 ∧ (s - 1) / 3 ≤ 8 * k + 1) := by omega
      rw [ite_eq_right hne]
      split
      · omega
      · split
        · split <;> omega
        · split
          · split <;> omega
          · split
            · omega
            · split <;> omega

/-- Unconditional carry propagation: ANY carry sequence starting in `{1, 2}` at `R - 30 * k`
equals `fourthCorridorPre k s` at every group `R - s` for `1 ≤ s ≤ 30 * k - 1`. -/
theorem corridor_pre_of_any_start (k : Nat) (hk : 3 ≤ k) (preSeq : Nat → Nat)
    (h30 : preSeq ((12 * k + 1) * (6 * k + 1) - 30 * k) = 1 ∨
      preSeq ((12 * k + 1) * (6 * k + 1) - 30 * k) = 2)
    (hstep : ∀ g : Nat, preSeq (g + 1) = corridorCarry k g (preSeq g))
    (s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 30 * k - 1) :
    preSeq ((12 * k + 1) * (6 * k + 1) - s) = fourthCorridorPre k s := by
  have hR : 30 * k < (12 * k + 1) * (6 * k + 1) := bound_30k_lt_R hk
  suffices h : ∀ t : Nat, t ≤ 30 * k - 2 →
      preSeq ((12 * k + 1) * (6 * k + 1) - (30 * k - 1 - t)) =
        fourthCorridorPre k (30 * k - 1 - t) by
    have ht : 30 * k - 1 - s ≤ 30 * k - 2 := by omega
    have hsub : 30 * k - 1 - (30 * k - 1 - s) = s := by omega
    simpa [hsub] using h (30 * k - 1 - s) ht
  intro t ht
  induction t with
  | zero =>
    have hsub0 : 30 * k - 1 - 0 = 30 * k - 1 := by omega
    rw [hsub0, fourthCorridorPre_30k_sub_one k hk]
    have hsucc : (12 * k + 1) * (6 * k + 1) - (30 * k - 1) =
        ((12 * k + 1) * (6 * k + 1) - 30 * k) + 1 := by omega
    rw [hsucc, hstep]
    have ⟨hanc1, hanc2⟩ := corridor_anchor k hk
    rcases h30 with h1 | h2
    · rw [h1]; exact hanc1
    · rw [h2]; exact hanc2
  | succ t ih =>
    have hs'_ge : 2 ≤ 30 * k - 1 - t := by omega
    have hs'_le : 30 * k - 1 - t ≤ 30 * k := by omega
    have hstep_s : 30 * k - 1 - (t + 1) = (30 * k - 1 - t) - 1 := by omega
    have hsucc : (12 * k + 1) * (6 * k + 1) - ((30 * k - 1 - t) - 1) =
        ((12 * k + 1) * (6 * k + 1) - (30 * k - 1 - t)) + 1 := by omega
    rw [hstep_s, hsucc, hstep, ih (by omega)]
    exact corridor_carry_transition k (30 * k - 1 - t) hk (by omega) hs'_le

/-- Direct corollary: for any carry sequence starting in `{1, 2}` at `R - 30 * k`, the exact
group sweep equals `fourthCorridorV k s i` for all `1 ≤ s ≤ 30 * k - 1` and `i < 4 * k`. -/
theorem corridor_offset_of_any_start (k : Nat) (hk : 3 ≤ k) (preSeq : Nat → Nat)
    (h30 : preSeq ((12 * k + 1) * (6 * k + 1) - 30 * k) = 1 ∨
      preSeq ((12 * k + 1) * (6 * k + 1) - 30 * k) = 2)
    (hstep : ∀ g : Nat, preSeq (g + 1) = corridorCarry k g (preSeq g))
    (s i : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 30 * k - 1) (hi : i < 4 * k) :
    corridorOffsetAux k (((12 * k + 1) * (6 * k + 1) - s) * (4 * k + 1))
      (preSeq ((12 * k + 1) * (6 * k + 1) - s)) i = fourthCorridorV k s i := by
  rw [corridor_pre_of_any_start k hk preSeq h30 hstep s hs1 hs2]
  exact corridor_offset_exact k s i hk hs1 (by omega) hi

/-- Bounds on the closed-form corridor offset: `1 ≤ fourthCorridorV k s i ≤ 3` everywhere. -/
theorem fourthCorridorV_bounds (k s i : Nat) :
    1 ≤ fourthCorridorV k s i ∧ fourthCorridorV k s i ≤ 3 := by
  unfold fourthCorridorV
  dsimp only
  repeat (first | split | omega)

end SelfBanningRowsOpeningRunDeparture
