/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs

/-!
# Fourth-Symbol Recurrence, Exact Least Period `P₄`, and `n ≡ 6 (mod 12)` Exclusion

Pure-kernel (zero Mathlib imports, zero `sorry`, zero `native_decide`) formalization of:

1. Decidable Boolean and propositional predicates `occ2`, `occ3`, `hit2`, `hit3`, `hit`,
   `has12`, `has23`, `has123` for the second- and third-symbol clocks at `n = 6 * k` (`k ≥ 1`).
2. The purely algebraic proof of the three obstruction exclusions (`no_pattern1`, `no_pattern2`,
   `no_pattern3`) with zero case-tree certificates.
3. The computable uncapped fourth-symbol group schedule (`groupStepV`, `groupOffsetAux`,
   `groupCarry`, `schedPre`, `schedOff`, `isFourthPos`), its global invariant `sched_invariant`,
   and exact periodicity `schedPre_periodic`, `schedOff_periodic`, `isFourthPos_periodic`.
4. Exact characterization `fourth_symbol_iff_of_lower` of `selfBanningRow (6 * k) t = 6 * k + 3`,
   pure periodicity `rowProj_four_periodic_of_lower`, and exact least eventual period
   `rowProj_four_least_period_of_lower` with `P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`.
5. Fifth-symbol exclusion `six_mod_twelve_no_fifth_of_lower` for every odd `k ≥ 1` (`n ≡ 6 mod 12`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### 1. Lower-symbol predicates (`occ2`, `occ3`) and group hit predicates -/

/-- Symbol 2 (`6*k + 1`) occurs in row `q` at residue `r` (for `n = 6 * k`). -/
def occ2 (k q r : Nat) : Prop :=
  q % (6 * k + 1) < 6 * k ∧ r = 1 + q % (6 * k + 1)

/-- Symbol 3 (`6*k + 2`) occurs in row `q` at residue `r` (for `n = 6 * k`). -/
def occ3 (k q r : Nat) : Prop :=
  let m := 6 * k + 1
  let h1 := 3 * k + 1
  let qR := q % (m * h1)
  let b := qR / h1
  let j := qR % h1
  j < 3 * k ∧ r = 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0

/-- Symbol 2 hits slot `(i, v)` inside the group starting at row `q`. -/
def hit2 (k q i v : Nat) : Prop :=
  i < 2 * k ∧ occ2 k (q + i) (3 * i + v)

/-- Symbol 3 hits slot `(i, v)` inside the group starting at row `q`. -/
def hit3 (k q i v : Nat) : Prop :=
  i < 2 * k ∧ occ3 k (q + i) (3 * i + v)

/-- Either Symbol 2 or Symbol 3 hits slot `(i, v)` inside the group starting at row `q`. -/
def hit (k q i v : Nat) : Prop :=
  hit2 k q i v ∨ hit3 k q i v

/-- Pattern `[12]` in group starting at `q`. -/
def has12 (k q : Nat) : Prop :=
  ∃ i1 i2 : Nat, i1 ≤ i2 ∧ hit k q i1 1 ∧ hit k q i2 2

/-- Pattern `[23]` in group starting at `q`. -/
def has23 (k q : Nat) : Prop :=
  ∃ i2 i3 : Nat, i2 ≤ i3 ∧ hit k q i2 2 ∧ hit k q i3 3

/-- Pattern `[123]` in group starting at `q`. -/
def has123 (k q : Nat) : Prop :=
  ∃ i1 i2 i3 : Nat, i1 ≤ i2 ∧ i2 ≤ i3 ∧ hit k q i1 1 ∧ hit k q i2 2 ∧ hit k q i3 3

/-- Computable `Bool` version of `occ2`. -/
def occ2B (k q r : Nat) : Bool :=
  decide (q % (6 * k + 1) < 6 * k) && (r == 1 + q % (6 * k + 1))

/-- Computable `Bool` version of `occ3`. -/
def occ3B (k q r : Nat) : Bool :=
  let m := 6 * k + 1
  let h1 := 3 * k + 1
  let qR := q % (m * h1)
  let b := qR / h1
  let j := qR % h1
  decide (j < 3 * k) && (r == 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0)

/-- Computable `Bool` version of `hit2`. -/
def hit2B (k q i v : Nat) : Bool :=
  decide (i < 2 * k) && occ2B k (q + i) (3 * i + v)

/-- Computable `Bool` version of `hit3`. -/
def hit3B (k q i v : Nat) : Bool :=
  decide (i < 2 * k) && occ3B k (q + i) (3 * i + v)

/-- Computable `Bool` version of `hit`. -/
def hitB (k q i v : Nat) : Bool :=
  hit2B k q i v || hit3B k q i v

theorem occ2B_eq_true_iff (k q r : Nat) : occ2B k q r = true ↔ occ2 k q r := by
  simp [occ2B, occ2]

theorem occ3B_eq_true_iff (k q r : Nat) : occ3B k q r = true ↔ occ3 k q r := by
  simp [occ3B, occ3]

theorem hit2B_eq_true_iff (k q i v : Nat) : hit2B k q i v = true ↔ hit2 k q i v := by
  simp [hit2B, hit2, occ2B_eq_true_iff]

theorem hit3B_eq_true_iff (k q i v : Nat) : hit3B k q i v = true ↔ hit3 k q i v := by
  simp [hit3B, hit3, occ3B_eq_true_iff]

theorem hitB_eq_true_iff (k q i v : Nat) : hitB k q i v = true ↔ hit k q i v := by
  simp [hitB, hit, hit2B_eq_true_iff, hit3B_eq_true_iff]

theorem hitB_eq_false_iff (k q i v : Nat) : hitB k q i v = false ↔ ¬ hit k q i v := by
  rw [← hitB_eq_true_iff]
  cases hitB k q i v <;> simp

/-! ### 2. Elementary modular arithmetic and clock periodicity helpers -/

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

theorem occ2_unique {k q r1 r2 : Nat} (h1 : occ2 k q r1) (h2 : occ2 k q r2) : r1 = r2 :=
  h1.2.trans h2.2.symm

theorem occ3_unique {k q r1 r2 : Nat} (h1 : occ3 k q r1) (h2 : occ3 k q r2) : r1 = r2 :=
  h1.2.trans h2.2.symm

theorem occ2_add_period (k q r s : Nat) :
    occ2 k (q + s * (6 * k + 1)) r ↔ occ2 k q r := by
  simp [occ2, Nat.add_mul_mod_self_right]

theorem occ2_add_R (k q r s : Nat) :
    occ2 k (q + s * ((6 * k + 1) * (3 * k + 1))) r ↔ occ2 k q r := by
  have heq : q + s * ((6 * k + 1) * (3 * k + 1)) = q + (s * (3 * k + 1)) * (6 * k + 1) := by
    ac_rfl
  rw [heq]
  exact occ2_add_period k q r (s * (3 * k + 1))

theorem occ3_add_R (k q r s : Nat) :
    occ3 k (q + s * ((6 * k + 1) * (3 * k + 1))) r ↔ occ3 k q r := by
  simp [occ3, Nat.add_mul_mod_self_right]

theorem hit2_add_R (k q i v s : Nat) :
    hit2 k (q + s * ((6 * k + 1) * (3 * k + 1))) i v ↔ hit2 k q i v := by
  unfold hit2
  have heq : q + s * ((6 * k + 1) * (3 * k + 1)) + i =
      (q + i) + s * ((6 * k + 1) * (3 * k + 1)) := by omega
  rw [heq, occ2_add_R]

theorem hit3_add_R (k q i v s : Nat) :
    hit3 k (q + s * ((6 * k + 1) * (3 * k + 1))) i v ↔ hit3 k q i v := by
  unfold hit3
  have heq : q + s * ((6 * k + 1) * (3 * k + 1)) + i =
      (q + i) + s * ((6 * k + 1) * (3 * k + 1)) := by omega
  rw [heq, occ3_add_R]

theorem hit_add_R (k q i v s : Nat) :
    hit k (q + s * ((6 * k + 1) * (3 * k + 1))) i v ↔ hit k q i v := by
  unfold hit
  rw [hit2_add_R, hit3_add_R]

theorem hitB_add_R (k q i v s : Nat) :
    hitB k (q + s * ((6 * k + 1) * (3 * k + 1))) i v = hitB k q i v := by
  apply Bool.eq_iff_iff.2
  rw [hitB_eq_true_iff, hitB_eq_true_iff]
  exact hit_add_R k q i v s

/-! ### 3. Purely algebraic obstruction exclusions (Patterns 1, 2, 3) -/

theorem hit2_eq {k q i v : Nat} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (h : hit2 k q i v) : 2 * i + v = q % (6 * k + 1) + 1 := by
  rcases h with ⟨hi, _, hr⟩
  have hmod : (q + i) % (6 * k + 1) = (q % (6 * k + 1) + i) % (6 * k + 1) :=
    add_mod_eq q i (6 * k + 1)
  rw [hmod] at hr
  have hu : q % (6 * k + 1) < 6 * k + 1 := Nat.mod_lt q (by omega)
  rcases mod_add_cases hu (by omega : i < 6 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩
  · omega
  · omega

theorem hit2_no_adj {k q i1 i2 v : Nat} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (h1 : hit2 k q i1 v) (h2 : hit2 k q i2 (v + 1)) : False := by
  have e1 := hit2_eq hk hv1 (by omega) h1
  have e2 := hit2_eq hk (by omega) (by omega) h2
  omega

theorem hit2_one_gt_three {k q i1 i3 : Nat} (hk : 1 ≤ k)
    (h1 : hit2 k q i1 1) (h3 : hit2 k q i3 3) : i3 < i1 := by
  have e1 := hit2_eq hk (by omega) (by omega) h1
  have e3 := hit2_eq hk (by omega) (by omega) h3
  omega

theorem hit2_lvl2_range {k q i : Nat} (hk : 1 ≤ k) (h : hit2 k q i 2) :
    (q % (6 * k + 1)) % 2 = 1 ∧ q % (6 * k + 1) ≤ 4 * k - 1 := by
  have hi : i < 2 * k := h.1
  have e := hit2_eq hk (by omega) (by omega) h
  omega

theorem hit2_lvl3_ge_two {k q i : Nat} (hk : 1 ≤ k) (h : hit2 k q i 3) :
    2 ≤ q % (6 * k + 1) := by
  have e := hit2_eq hk (by omega) (by omega) h
  omega

theorem hit2_lvl2_no_consec {k q i1 i2 : Nat} (hk : 1 ≤ k)
    (h1 : hit2 k q i1 2) (h2 : hit2 k (q + (2 * k + 1)) i2 2) : False := by
  have ⟨hodd1, hle1⟩ := hit2_lvl2_range hk h1
  have ⟨hodd2, _⟩ := hit2_lvl2_range hk h2
  have hmod : (q + (2 * k + 1)) % (6 * k + 1) =
      (q % (6 * k + 1) + (2 * k + 1)) % (6 * k + 1) :=
    add_mod_eq q (2 * k + 1) (6 * k + 1)
  have hlt : q % (6 * k + 1) + (2 * k + 1) < 6 * k + 1 := by omega
  rw [hmod, Nat.mod_eq_of_lt hlt] at hodd2
  omega

theorem hit3_bounds {k q i v : Nat} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (h : hit3 k q i v) :
    q % (3 * k + 1) + i < 3 * k ∧
    2 * (q % (3 * k + 1)) + 1 ≤ i + v ∧
    i + v ≤ 2 * (q % (3 * k + 1)) + 2 ∧
    (q % (3 * k + 1) = 0 → v = 2 → q % (6 * k + 1) = 0) := by
  rcases h with ⟨hi, hjlt, hr⟩
  have hdvd_h1 : (3 * k + 1) ∣ ((6 * k + 1) * (3 * k + 1)) :=
    Nat.dvd_mul_left (3 * k + 1) (6 * k + 1)
  have hdvd_m : (6 * k + 1) ∣ ((6 * k + 1) * (3 * k + 1)) :=
    Nat.dvd_mul_right (6 * k + 1) (3 * k + 1)
  have hj_eq : (q + i) % ((6 * k + 1) * (3 * k + 1)) % (3 * k + 1) =
      (q % (3 * k + 1) + i) % (3 * k + 1) := by
    rw [Nat.mod_mod_of_dvd (q + i) hdvd_h1, add_mod_eq]
  have hx_lt : q % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt q (by omega)
  rcases mod_add_cases hx_lt (by omega : i < 3 * k + 1) with ⟨hxi_lt, hxi_mod⟩ | ⟨hxi_ge, hxi_mod⟩
  · have hj_val : (q + i) % ((6 * k + 1) * (3 * k + 1)) % (3 * k + 1) = q % (3 * k + 1) + i :=
      hj_eq.trans hxi_mod
    rw [hj_val] at hjlt hr
    have hdelta_le : (if ((q + i) % ((6 * k + 1) * (3 * k + 1)) / (3 * k + 1)) % 2 = 0 ∧
        (q + i) % ((6 * k + 1) * (3 * k + 1)) / (3 * k + 1) ≤ 2 * (q % (3 * k + 1) + i)
        then 1 else 0) ≤ 1 := by
      split <;> omega
    refine ⟨hjlt, by omega, by omega, ?_⟩
    intro hx0 hv2
    have hi0 : i = 0 := by omega
    subst hi0
    subst hv2
    simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, hx0] at hr
    have hb0 : q % ((6 * k + 1) * (3 * k + 1)) / (3 * k + 1) = 0 := by
      split at hr
      · rename_i hcond
        exact Nat.eq_zero_of_le_zero hcond.2
      · omega
    have hqR_mod : q % ((6 * k + 1) * (3 * k + 1)) % (3 * k + 1) = 0 := by
      rw [Nat.mod_mod_of_dvd q hdvd_h1, hx0]
    have hqR0 : q % ((6 * k + 1) * (3 * k + 1)) = 0 := by
      have hdm := Nat.div_add_mod (q % ((6 * k + 1) * (3 * k + 1))) (3 * k + 1)
      rw [hb0, hqR_mod] at hdm
      omega
    rw [← Nat.mod_mod_of_dvd q hdvd_m, hqR0, Nat.zero_mod]
  · have hj_val : (q + i) % ((6 * k + 1) * (3 * k + 1)) % (3 * k + 1) =
        q % (3 * k + 1) + i - (3 * k + 1) :=
      hj_eq.trans hxi_mod
    rw [hj_val] at hr
    have hdelta_le : (if ((q + i) % ((6 * k + 1) * (3 * k + 1)) / (3 * k + 1)) % 2 = 0 ∧
        (q + i) % ((6 * k + 1) * (3 * k + 1)) / (3 * k + 1) ≤
          2 * (q % (3 * k + 1) + i - (3 * k + 1))
        then 1 else 0) ≤ 1 := by
      split <;> omega
    omega

theorem hit3_no_le_adj {k q i1 i2 v : Nat} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (hle : i1 ≤ i2) (h1 : hit3 k q i1 v) (h2 : hit3 k q i2 (v + 1)) : False := by
  have ⟨_, h1lo, _, _⟩ := hit3_bounds hk hv1 (by omega) h1
  have ⟨_, _, h2hi, _⟩ := hit3_bounds hk (by omega) (by omega) h2
  have heq : i1 = i2 := by omega
  subst heq
  have hr := occ3_unique h1.2 h2.2
  omega

theorem hit3_one_gt_three {k q i1 i3 : Nat} (hk : 1 ≤ k)
    (h1 : hit3 k q i1 1) (h3 : hit3 k q i3 3) : i3 < i1 := by
  have ⟨_, h1lo, _, _⟩ := hit3_bounds hk (by omega) (by omega) h1
  have ⟨_, _, h3hi, _⟩ := hit3_bounds hk (by omega) (by omega) h3
  omega

theorem hit3_x_le_k {k q i v : Nat} (hk : 1 ≤ k) (hv1 : 1 ≤ v) (hv3 : v ≤ 3)
    (h : hit3 k q i v) : q % (3 * k + 1) ≤ k := by
  have ⟨hxi, hlo, _, _⟩ := hit3_bounds hk hv1 hv3 h
  omega

theorem hit3_lvl3_x_pos {k q i : Nat} (hk : 1 ≤ k) (h : hit3 k q i 3) :
    1 ≤ q % (3 * k + 1) := by
  have ⟨_, _, hhi, _⟩ := hit3_bounds hk (by omega) (by omega) h
  omega

theorem has12_x_le {k q : Nat} (hk : 1 ≤ k) (h : has12 k q) :
    q % (3 * k + 1) ≤ k := by
  rcases h with ⟨i1, i2, _, h1 | h1, h2 | h2⟩
  · exact False.elim (hit2_no_adj hk (by omega) (by omega) h1 h2)
  · exact hit3_x_le_k hk (by omega) (by omega) h2
  · exact hit3_x_le_k hk (by omega) (by omega) h1
  · exact hit3_x_le_k hk (by omega) (by omega) h1

theorem has23_x_range {k q : Nat} (hk : 1 ≤ k) (h : has23 k q) :
    1 ≤ q % (3 * k + 1) ∧ q % (3 * k + 1) ≤ k := by
  rcases h with ⟨i2, i3, hle, h2 | h2, h3 | h3⟩
  · exact False.elim (hit2_no_adj hk (by omega) (by omega) h2 h3)
  · exact ⟨hit3_lvl3_x_pos hk h3, hit3_x_le_k hk (by omega) (by omega) h3⟩
  · refine ⟨?_, hit3_x_le_k hk (by omega) (by omega) h2⟩
    rcases Nat.eq_zero_or_pos (q % (3 * k + 1)) with hx0 | hpos
    · have hu0 : q % (6 * k + 1) = 0 := (hit3_bounds hk (by omega) (by omega) h2).2.2.2 hx0 rfl
      have hu2 : 2 ≤ q % (6 * k + 1) := hit2_lvl3_ge_two hk h3
      omega
    · omega
  · exact False.elim (hit3_no_le_adj hk (by omega) (by omega) hle h2 h3)

/-- Pattern 1: `[123]` never occurs in any group. -/
theorem no_pattern1 {k q : Nat} (hk : 1 ≤ k) : ¬ has123 k q := by
  rintro ⟨i1, i2, i3, h12, h23, h1, h2, h3⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hit2_no_adj hk (by omega) (by omega) h1 h2
  · exact hit2_no_adj hk (by omega) (by omega) h1 h2
  · have := hit2_one_gt_three hk h1 h3; omega
  · exact hit3_no_le_adj hk (by omega) (by omega) h23 h2 h3
  · exact hit2_no_adj hk (by omega) (by omega) h2 h3
  · have := hit3_one_gt_three hk h1 h3; omega
  · exact hit3_no_le_adj hk (by omega) (by omega) h12 h1 h2
  · exact hit3_no_le_adj hk (by omega) (by omega) h12 h1 h2

/-- Pattern 2: `[12]` in group `g` and `[23]` in group `g + 1` never occur. -/
theorem no_pattern2 {k q : Nat} (hk : 1 ≤ k) :
    ¬ (has12 k q ∧ has23 k (q + (2 * k + 1))) := by
  rintro ⟨h12, h23⟩
  have hx0 : q % (3 * k + 1) ≤ k := has12_x_le hk h12
  have ⟨hx1_lo, hx1_hi⟩ := has23_x_range hk h23
  rw [add_mod_eq] at hx1_lo hx1_hi
  rcases mod_add_cases (by omega : q % (3 * k + 1) < 3 * k + 1)
      (by omega : 2 * k + 1 < 3 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega

/-- Pattern 3: `[2]` in `g`, `[2]` in `g + 1`, and `[23]` in `g + 2` never occur. -/
theorem no_pattern3 {k q : Nat} (hk : 1 ≤ k) :
    ¬ ((∃ i0 : Nat, hit k q i0 2) ∧
       (∃ i1 : Nat, hit k (q + (2 * k + 1)) i1 2) ∧
       has23 k (q + 2 * (2 * k + 1))) := by
  rintro ⟨⟨i0, h0⟩, ⟨i1, h1⟩, h23⟩
  have hstep2 : q + 2 * (2 * k + 1) = (q + (2 * k + 1)) + (2 * k + 1) := by omega
  rw [hstep2] at h23
  have ⟨hx2_lo, hx2_hi⟩ := has23_x_range hk h23
  have hx1_mod : ((q + (2 * k + 1)) + (2 * k + 1)) % (3 * k + 1) =
      ((q + (2 * k + 1)) % (3 * k + 1) + (2 * k + 1)) % (3 * k + 1) :=
    add_mod_eq (q + (2 * k + 1)) (2 * k + 1) (3 * k + 1)
  rw [hx1_mod] at hx2_lo hx2_hi
  have hx1_lt : (q + (2 * k + 1)) % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt _ (by omega)
  have hx1_range : k + 1 ≤ (q + (2 * k + 1)) % (3 * k + 1) ∧
      (q + (2 * k + 1)) % (3 * k + 1) ≤ 2 * k := by
    rcases mod_add_cases hx1_lt (by omega : 2 * k + 1 < 3 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      omega
  have hx0_mod : (q + (2 * k + 1)) % (3 * k + 1) =
      (q % (3 * k + 1) + (2 * k + 1)) % (3 * k + 1) :=
    add_mod_eq q (2 * k + 1) (3 * k + 1)
  have hx0_lt : q % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt q (by omega)
  have hx0_gt : k < q % (3 * k + 1) := by
    rcases mod_add_cases hx0_lt (by omega : 2 * k + 1 < 3 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      omega
  have h0_s2 : hit2 k q i0 2 := by
    rcases h0 with h0 | h0
    · exact h0
    · have := hit3_x_le_k hk (by omega) (by omega) h0; omega
  have h1_s2 : hit2 k (q + (2 * k + 1)) i1 2 := by
    rcases h1 with h1 | h1
    · exact h1
    · have := hit3_x_le_k hk (by omega) (by omega) h1; omega
  exact hit2_lvl2_no_consec hk h0_s2 h1_s2

/-! ### 4. Computable uncapped fourth-symbol group schedule and its invariants -/

/-- Single bump step for offset `v` at slot `i` of group `q`. -/
def groupStep1 (k q i v : Nat) : Nat :=
  if v ≤ 3 ∧ hitB k q i v = true then v + 1 else v

/-- Advance offset `v` at slot `i` of group `q` while `v ≤ 3` and `(i, v)` is hit by S2 or S3. -/
def groupStepV (k q i v : Nat) : Nat :=
  groupStep1 k q i (groupStep1 k q i (groupStep1 k q i v))

/-- Sweep slots `0, 1, ..., last` in group starting at `q` from incoming offset `pre`. -/
def groupOffsetAux (k q pre : Nat) : Nat → Nat
  | 0 => groupStepV k q 0 pre
  | i + 1 => groupStepV k q (i + 1) (groupOffsetAux k q pre i)

/-- Outgoing carry offset from group `g` into group `g + 1`. -/
def groupCarry (k g pre : Nat) : Nat :=
  max 1 (groupOffsetAux k (g * (2 * k + 1)) pre (2 * k - 1) - 1)

/-- Incoming offset `pre(g)` of group `g` in the uncapped fourth-symbol schedule. -/
def schedPre (k : Nat) : Nat → Nat
  | 0 => 1
  | g + 1 => groupCarry k g (schedPre k g)

/-- Offset `v_g(i)` of the fourth symbol at slot `i` of group `g`. -/
def schedOff (k g i : Nat) : Nat :=
  groupOffsetAux k (g * (2 * k + 1)) (schedPre k g) i

/-- Scheduled fourth-symbol positions at `n = 6 * k`. -/
def isFourthPos (k t : Nat) : Prop :=
  let m := 6 * k + 1
  let q := t / m
  let r := t % m
  q % (2 * k + 1) < 2 * k ∧
    r = 3 * (q % (2 * k + 1)) + schedOff k (q / (2 * k + 1)) (q % (2 * k + 1))

/-- Computable `Bool` version of `isFourthPos`. -/
def isFourthPosB (k t : Nat) : Bool :=
  let m := 6 * k + 1
  let q := t / m
  let r := t % m
  decide (q % (2 * k + 1) < 2 * k) &&
    (r == 3 * (q % (2 * k + 1)) + schedOff k (q / (2 * k + 1)) (q % (2 * k + 1)))

theorem isFourthPosB_eq_true_iff (k t : Nat) : isFourthPosB k t = true ↔ isFourthPos k t := by
  simp [isFourthPosB, isFourthPos]

private theorem groupStep1_ge (k q i v : Nat) : v ≤ groupStep1 k q i v := by
  unfold groupStep1
  split <;> omega

private theorem groupStep1_le_four (k q i v : Nat) (hv : v ≤ 4) : groupStep1 k q i v ≤ 4 := by
  unfold groupStep1
  split <;> omega

private theorem groupStep1_add_R (k q i v s : Nat) :
    groupStep1 k (q + s * ((6 * k + 1) * (3 * k + 1))) i v = groupStep1 k q i v := by
  unfold groupStep1
  simp [hitB_add_R]

private theorem groupStep1_cases (k q i v : Nat) :
    (groupStep1 k q i v = v ∧ (v ≤ 3 → ¬ hit k q i v)) ∨
    (groupStep1 k q i v = v + 1 ∧ v ≤ 3 ∧ hit k q i v) := by
  unfold groupStep1
  split
  · rename_i h
    exact Or.inr ⟨rfl, h.1, (hitB_eq_true_iff k q i v).1 h.2⟩
  · rename_i h
    exact Or.inl ⟨rfl, fun hv hh => h ⟨hv, (hitB_eq_true_iff k q i v).2 hh⟩⟩

theorem groupStepV_ge (k q i v : Nat) : v ≤ groupStepV k q i v :=
  Nat.le_trans (groupStep1_ge k q i v)
    (Nat.le_trans (groupStep1_ge k q i _) (groupStep1_ge k q i _))

theorem groupStepV_le_four (k q i v : Nat) (hv : v ≤ 4) : groupStepV k q i v ≤ 4 :=
  groupStep1_le_four k q i _ (groupStep1_le_four k q i _ (groupStep1_le_four k q i v hv))

theorem groupStepV_add_R (k q i v s : Nat) :
    groupStepV k (q + s * ((6 * k + 1) * (3 * k + 1))) i v = groupStepV k q i v := by
  unfold groupStepV
  rw [groupStep1_add_R, groupStep1_add_R, groupStep1_add_R]

theorem groupStepV_not_hit {k q i v : Nat} (hv1 : 1 ≤ v) (hle : groupStepV k q i v ≤ 3) :
    ¬ hit k q i (groupStepV k q i v) := by
  unfold groupStepV at hle ⊢
  rcases groupStep1_cases k q i v with ⟨e1, h1⟩ | ⟨e1, _, _⟩
  · rcases groupStep1_cases k q i (groupStep1 k q i v) with ⟨e2, h2⟩ | ⟨e2, _, _⟩
    · rcases groupStep1_cases k q i (groupStep1 k q i (groupStep1 k q i v)) with ⟨e3, h3⟩ | ⟨e3, _, hh3⟩
      · rw [e3]; exact h3 (by omega)
      · rw [e2, e1] at hh3; exact False.elim (h1 (by omega) hh3)
    · rw [e1] at e2
      rcases groupStep1_cases k q i (groupStep1 k q i (groupStep1 k q i v)) with ⟨e3, h3⟩ | ⟨e3, _, _⟩
      · rw [e3]; exact h3 (by omega)
      · rw [e3, e2] at hle
        exfalso
        have hstep := groupStep1_cases k q i v
        rcases hstep with ⟨_, hn⟩ | ⟨he, _, _⟩
        · have hstep2 := groupStep1_cases k q i (groupStep1 k q i v)
          rw [e1] at hstep2
          rcases hstep2 with ⟨_, _⟩ | ⟨_, _, hh2⟩
          · omega
          · exact hn (by omega) hh2
        · omega
  · rcases groupStep1_cases k q i (groupStep1 k q i v) with ⟨e2, h2⟩ | ⟨e2, _, _⟩
    · rcases groupStep1_cases k q i (groupStep1 k q i (groupStep1 k q i v)) with ⟨e3, h3⟩ | ⟨e3, _, hh3⟩
      · rw [e3]; exact h3 (by omega)
      · rw [e2] at hh3; exact False.elim (h2 (by omega) hh3)
    · rcases groupStep1_cases k q i (groupStep1 k q i (groupStep1 k q i v)) with ⟨e3, h3⟩ | ⟨e3, _, _⟩
      · rw [e3]; exact h3 (by omega)
      · omega

theorem groupStepV_between_hit {k q i v u : Nat} (hlo : v ≤ u) (hhi : u < groupStepV k q i v) :
    hit k q i u := by
  unfold groupStepV at hhi
  let v1 := groupStep1 k q i v
  let v2 := groupStep1 k q i v1
  let v3 := groupStep1 k q i v2
  change u < v3 at hhi
  rcases groupStep1_cases k q i v with ⟨e1, _⟩ | ⟨e1, _, hh1⟩ <;>
  rcases groupStep1_cases k q i v1 with ⟨e2, _⟩ | ⟨e2, _, hh2⟩ <;>
  rcases groupStep1_cases k q i v2 with ⟨e3, _⟩ | ⟨e3, _, hh3⟩
  · change v1 = v at e1; change v2 = v1 at e2; change v3 = v2 at e3; omega
  · change v1 = v at e1; change v2 = v1 at e2; change v3 = v2 + 1 at e3
    have hu : u = v2 := by omega
    rwa [hu]
  · change v1 = v at e1; change v2 = v1 + 1 at e2; change v3 = v2 at e3
    have hu : u = v1 := by omega
    rwa [hu]
  · change v1 = v at e1; change v2 = v1 + 1 at e2; change v3 = v2 + 1 at e3
    have hcases : u = v1 ∨ u = v2 := by omega
    rcases hcases with rfl | rfl
    · exact hh2
    · exact hh3
  · change v1 = v + 1 at e1; change v2 = v1 at e2; change v3 = v2 at e3
    have hu : u = v := by omega
    rwa [hu]
  · change v1 = v + 1 at e1; change v2 = v1 at e2; change v3 = v2 + 1 at e3
    have hcases : u = v ∨ u = v2 := by omega
    rcases hcases with rfl | rfl
    · exact hh1
    · exact hh3
  · change v1 = v + 1 at e1; change v2 = v1 + 1 at e2; change v3 = v2 at e3
    have hcases : u = v ∨ u = v1 := by omega
    rcases hcases with rfl | rfl
    · exact hh1
    · exact hh2
  · change v1 = v + 1 at e1; change v2 = v1 + 1 at e2; change v3 = v2 + 1 at e3
    have hcases : u = v ∨ u = v1 ∨ u = v2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hh1
    · exact hh2
    · exact hh3

theorem groupStepV_eq_of_not_hit {k q i v : Nat} (h : ¬ hit k q i v) :
    groupStepV k q i v = v := by
  have hf : hitB k q i v = false := (hitB_eq_false_iff k q i v).2 h
  have h1 : groupStep1 k q i v = v := by simp [groupStep1, hf]
  unfold groupStepV
  rw [h1, h1, h1]

theorem groupStepV_ge_of_hits {k q i v : Nat} (hv : v ≤ 3) (h : hit k q i v) :
    v + 1 ≤ groupStepV k q i v := by
  have ht : hitB k q i v = true := (hitB_eq_true_iff k q i v).2 h
  have h1 : groupStep1 k q i v = v + 1 := by simp [groupStep1, hv, ht]
  unfold groupStepV
  rw [h1]
  exact Nat.le_trans (groupStep1_ge k q i (v + 1)) (groupStep1_ge k q i _)

theorem groupOffsetAux_ge (k q pre i : Nat) : pre ≤ groupOffsetAux k q pre i := by
  induction i with
  | zero => exact groupStepV_ge k q 0 pre
  | succ i ih => exact Nat.le_trans ih (groupStepV_ge k q (i + 1) _)

theorem groupOffsetAux_le_four (k q pre i : Nat) (hpre : pre ≤ 4) :
    groupOffsetAux k q pre i ≤ 4 := by
  induction i with
  | zero => exact groupStepV_le_four k q 0 pre hpre
  | succ i ih => exact groupStepV_le_four k q (i + 1) _ ih

theorem groupOffsetAux_mono (k q pre : Nat) {i1 i2 : Nat} (hle : i1 ≤ i2) :
    groupOffsetAux k q pre i1 ≤ groupOffsetAux k q pre i2 := by
  induction i2 with
  | zero =>
    have h0 : i1 = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ i2 ih =>
    by_cases heq : i1 = i2 + 1
    · subst heq
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (groupStepV_ge k q (i2 + 1) _)

theorem groupOffsetAux_add_R (k q pre i s : Nat) :
    groupOffsetAux k (q + s * ((6 * k + 1) * (3 * k + 1))) pre i = groupOffsetAux k q pre i := by
  induction i with
  | zero => exact groupStepV_add_R k q 0 pre s
  | succ i ih =>
    unfold groupOffsetAux
    rw [ih, groupStepV_add_R]

theorem groupCarry_add_R (k g pre s : Nat) :
    groupCarry k (g + s * ((6 * k + 1) * (3 * k + 1))) pre = groupCarry k g pre := by
  unfold groupCarry
  have heq : (g + s * ((6 * k + 1) * (3 * k + 1))) * (2 * k + 1) =
      g * (2 * k + 1) + (s * (2 * k + 1)) * ((6 * k + 1) * (3 * k + 1)) := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  rw [heq, groupOffsetAux_add_R]

private theorem groupOffsetAux_reach2 {k q pre i : Nat} (hpre : pre ≤ 1)
    (hge : 2 ≤ groupOffsetAux k q pre i) : ∃ i1 : Nat, i1 ≤ i ∧ hit k q i1 1 := by
  induction i with
  | zero =>
    have hlt : 1 < groupStepV k q 0 pre := by simp [groupOffsetAux] at hge; omega
    exact ⟨0, Nat.le_refl 0, groupStepV_between_hit (v := pre) (u := 1) hpre hlt⟩
  | succ i ih =>
    by_cases hprev : 2 ≤ groupOffsetAux k q pre i
    · obtain ⟨i1, hi1, hh⟩ := ih hprev
      exact ⟨i1, by omega, hh⟩
    · have hlt : 1 < groupStepV k q (i + 1) (groupOffsetAux k q pre i) := by
        simp [groupOffsetAux] at hge; omega
      exact ⟨i + 1, Nat.le_refl _,
        groupStepV_between_hit (v := groupOffsetAux k q pre i) (u := 1) (by omega) hlt⟩

private theorem groupOffsetAux_reach3_hit2 {k q pre i : Nat} (hpre : pre ≤ 2)
    (hge : 3 ≤ groupOffsetAux k q pre i) : ∃ i2 : Nat, i2 ≤ i ∧ hit k q i2 2 := by
  induction i with
  | zero =>
    have hlt : 2 < groupStepV k q 0 pre := by simp [groupOffsetAux] at hge; omega
    exact ⟨0, Nat.le_refl 0, groupStepV_between_hit (v := pre) (u := 2) hpre hlt⟩
  | succ i ih =>
    by_cases hprev : 3 ≤ groupOffsetAux k q pre i
    · obtain ⟨i2, hi2, hh⟩ := ih hprev
      exact ⟨i2, by omega, hh⟩
    · have hlt : 2 < groupStepV k q (i + 1) (groupOffsetAux k q pre i) := by
        simp [groupOffsetAux] at hge; omega
      exact ⟨i + 1, Nat.le_refl _,
        groupStepV_between_hit (v := groupOffsetAux k q pre i) (u := 2) (by omega) hlt⟩

private theorem groupOffsetAux_reach3_from1 {k q i : Nat}
    (hge : 3 ≤ groupOffsetAux k q 1 i) :
    ∃ i1 i2 : Nat, i1 ≤ i2 ∧ i2 ≤ i ∧ hit k q i1 1 ∧ hit k q i2 2 := by
  induction i with
  | zero =>
    have hlt1 : 1 < groupStepV k q 0 1 := by simp [groupOffsetAux] at hge; omega
    have hlt2 : 2 < groupStepV k q 0 1 := by simp [groupOffsetAux] at hge; omega
    exact ⟨0, 0, Nat.le_refl 0, Nat.le_refl 0,
      groupStepV_between_hit (v := 1) (u := 1) (by omega) hlt1,
      groupStepV_between_hit (v := 1) (u := 2) (by omega) hlt2⟩
  | succ i ih =>
    by_cases hprev3 : 3 ≤ groupOffsetAux k q 1 i
    · obtain ⟨i1, i2, h12, hi2, hh1, hh2⟩ := ih hprev3
      exact ⟨i1, i2, h12, by omega, hh1, hh2⟩
    · have hlt2 : 2 < groupStepV k q (i + 1) (groupOffsetAux k q 1 i) := by
        simp [groupOffsetAux] at hge; omega
      by_cases hprev2 : 2 ≤ groupOffsetAux k q 1 i
      · obtain ⟨i1, hi1, hh1⟩ := groupOffsetAux_reach2 (Nat.le_refl 1) hprev2
        exact ⟨i1, i + 1, by omega, Nat.le_refl _, hh1,
          groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 2) (by omega) hlt2⟩
      · have hlt1 : 1 < groupStepV k q (i + 1) (groupOffsetAux k q 1 i) := by omega
        exact ⟨i + 1, i + 1, Nat.le_refl _, Nat.le_refl _,
          groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 1) (by omega) hlt1,
          groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 2) (by omega) hlt2⟩

private theorem groupOffsetAux_reach4_from2 {k q i : Nat}
    (hge : 4 ≤ groupOffsetAux k q 2 i) :
    ∃ i2 i3 : Nat, i2 ≤ i3 ∧ i3 ≤ i ∧ hit k q i2 2 ∧ hit k q i3 3 := by
  induction i with
  | zero =>
    have hlt2 : 2 < groupStepV k q 0 2 := by simp [groupOffsetAux] at hge; omega
    have hlt3 : 3 < groupStepV k q 0 2 := by simp [groupOffsetAux] at hge; omega
    exact ⟨0, 0, Nat.le_refl 0, Nat.le_refl 0,
      groupStepV_between_hit (v := 2) (u := 2) (by omega) hlt2,
      groupStepV_between_hit (v := 2) (u := 3) (by omega) hlt3⟩
  | succ i ih =>
    by_cases hprev4 : 4 ≤ groupOffsetAux k q 2 i
    · obtain ⟨i2, i3, h23, hi3, hh2, hh3⟩ := ih hprev4
      exact ⟨i2, i3, h23, by omega, hh2, hh3⟩
    · have hlt3 : 3 < groupStepV k q (i + 1) (groupOffsetAux k q 2 i) := by
        simp [groupOffsetAux] at hge; omega
      by_cases hprev3 : 3 ≤ groupOffsetAux k q 2 i
      · obtain ⟨i2, hi2, hh2⟩ := groupOffsetAux_reach3_hit2 (Nat.le_refl 2) hprev3
        exact ⟨i2, i + 1, by omega, Nat.le_refl _, hh2,
          groupStepV_between_hit (v := groupOffsetAux k q 2 i) (u := 3) (by omega) hlt3⟩
      · have hlt2 : 2 < groupStepV k q (i + 1) (groupOffsetAux k q 2 i) := by omega
        exact ⟨i + 1, i + 1, Nat.le_refl _, Nat.le_refl _,
          groupStepV_between_hit (v := groupOffsetAux k q 2 i) (u := 2) (by omega) hlt2,
          groupStepV_between_hit (v := groupOffsetAux k q 2 i) (u := 3) (by omega) hlt3⟩

private theorem groupOffsetAux_reach4_from1 {k q i : Nat}
    (hge : 4 ≤ groupOffsetAux k q 1 i) :
    ∃ i1 i2 i3 : Nat, i1 ≤ i2 ∧ i2 ≤ i3 ∧ i3 ≤ i ∧
      hit k q i1 1 ∧ hit k q i2 2 ∧ hit k q i3 3 := by
  induction i with
  | zero =>
    have hlt1 : 1 < groupStepV k q 0 1 := by simp [groupOffsetAux] at hge; omega
    have hlt2 : 2 < groupStepV k q 0 1 := by simp [groupOffsetAux] at hge; omega
    have hlt3 : 3 < groupStepV k q 0 1 := by simp [groupOffsetAux] at hge; omega
    exact ⟨0, 0, 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0,
      groupStepV_between_hit (v := 1) (u := 1) (by omega) hlt1,
      groupStepV_between_hit (v := 1) (u := 2) (by omega) hlt2,
      groupStepV_between_hit (v := 1) (u := 3) (by omega) hlt3⟩
  | succ i ih =>
    by_cases hprev4 : 4 ≤ groupOffsetAux k q 1 i
    · obtain ⟨i1, i2, i3, h12, h23, hi3, hh1, hh2, hh3⟩ := ih hprev4
      exact ⟨i1, i2, i3, h12, h23, by omega, hh1, hh2, hh3⟩
    · have hlt3 : 3 < groupStepV k q (i + 1) (groupOffsetAux k q 1 i) := by
        simp [groupOffsetAux] at hge; omega
      by_cases hprev3 : 3 ≤ groupOffsetAux k q 1 i
      · obtain ⟨i1, i2, h12, hi2, hh1, hh2⟩ := groupOffsetAux_reach3_from1 hprev3
        exact ⟨i1, i2, i + 1, h12, by omega, Nat.le_refl _, hh1, hh2,
          groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 3) (by omega) hlt3⟩
      · have hlt2 : 2 < groupStepV k q (i + 1) (groupOffsetAux k q 1 i) := by omega
        by_cases hprev2 : 2 ≤ groupOffsetAux k q 1 i
        · obtain ⟨i1, hi1, hh1⟩ := groupOffsetAux_reach2 (Nat.le_refl 1) hprev2
          exact ⟨i1, i + 1, i + 1, by omega, Nat.le_refl _, Nat.le_refl _, hh1,
            groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 2) (by omega) hlt2,
            groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 3) (by omega) hlt3⟩
        · have hlt1 : 1 < groupStepV k q (i + 1) (groupOffsetAux k q 1 i) := by omega
          exact ⟨i + 1, i + 1, i + 1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
            groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 1) (by omega) hlt1,
            groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 2) (by omega) hlt2,
            groupStepV_between_hit (v := groupOffsetAux k q 1 i) (u := 3) (by omega) hlt3⟩

/-- Core uncapped schedule invariant: for every `k ≥ 1` and every group `g`,
`schedPre k g ∈ {1, 2}` and `schedOff k g (2 * k - 1) ≤ 3`. -/
theorem sched_invariant (k : Nat) (hk : 1 ≤ k) (g : Nat) :
    (schedPre k g = 1 ∨ schedPre k g = 2) ∧ schedOff k g (2 * k - 1) ≤ 3 := by
  refine Nat.strongRecOn (motive := fun g =>
    (schedPre k g = 1 ∨ schedPre k g = 2) ∧ schedOff k g (2 * k - 1) ≤ 3) g ?_
  intro g ih
  have hpre : schedPre k g = 1 ∨ schedPre k g = 2 := by
    cases g with
    | zero => exact Or.inl rfl
    | succ g1 =>
      have ⟨_, hoff1⟩ := ih g1 (Nat.lt_succ_self g1)
      have heq : schedPre k (g1 + 1) = max 1 (schedOff k g1 (2 * k - 1) - 1) := rfl
      rw [heq]
      omega
  refine ⟨hpre, ?_⟩
  by_cases hle3 : schedOff k g (2 * k - 1) ≤ 3
  · exact hle3
  · exfalso
    have hge4 : 4 ≤ schedOff k g (2 * k - 1) := by omega
    rcases hpre with hpre1 | hpre2
    · unfold schedOff at hge4
      rw [hpre1] at hge4
      obtain ⟨i1, i2, i3, h12, h23, _, hh1, hh2, hh3⟩ := groupOffsetAux_reach4_from1 hge4
      exact no_pattern1 hk ⟨i1, i2, i3, h12, h23, hh1, hh2, hh3⟩
    · unfold schedOff at hge4
      rw [hpre2] at hge4
      obtain ⟨i2, i3, h23, _, hh2, hh3⟩ := groupOffsetAux_reach4_from2 hge4
      have hpat23 : has23 k (g * (2 * k + 1)) := ⟨i2, i3, h23, hh2, hh3⟩
      cases g with
      | zero =>
        simp [schedPre] at hpre2
      | succ g1 =>
        have ⟨hpre_g1, hoff_g1⟩ := ih g1 (Nat.lt_succ_self g1)
        have hcarry_g1 : schedPre k (g1 + 1) = max 1 (schedOff k g1 (2 * k - 1) - 1) := rfl
        have hoff_g1_eq3 : schedOff k g1 (2 * k - 1) = 3 := by omega
        have hq_step1 : (g1 + 1) * (2 * k + 1) = g1 * (2 * k + 1) + (2 * k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        rcases hpre_g1 with hpre_g1_1 | hpre_g1_2
        · have hge3 : 3 ≤ groupOffsetAux k (g1 * (2 * k + 1)) 1 (2 * k - 1) := by
            unfold schedOff at hoff_g1_eq3
            rw [hpre_g1_1] at hoff_g1_eq3
            omega
          obtain ⟨j1, j2, hj12, _, hhj1, hhj2⟩ := groupOffsetAux_reach3_from1 hge3
          rw [hq_step1] at hpat23
          exact no_pattern2 hk ⟨⟨j1, j2, hj12, hhj1, hhj2⟩, hpat23⟩
        · have hge3 : 3 ≤ groupOffsetAux k (g1 * (2 * k + 1)) 2 (2 * k - 1) := by
            unfold schedOff at hoff_g1_eq3
            rw [hpre_g1_2] at hoff_g1_eq3
            omega
          obtain ⟨j1, _, hhj1⟩ := groupOffsetAux_reach3_hit2 (Nat.le_refl 2) hge3
          cases g1 with
          | zero =>
            simp [schedPre] at hpre_g1_2
          | succ g0 =>
            have ⟨hpre_g0, hoff_g0⟩ := ih g0 (by omega)
            have hcarry_g0 : schedPre k (g0 + 1) = max 1 (schedOff k g0 (2 * k - 1) - 1) := rfl
            have hoff_g0_eq3 : schedOff k g0 (2 * k - 1) = 3 := by omega
            have hge3_g0 : 3 ≤ groupOffsetAux k (g0 * (2 * k + 1)) (schedPre k g0) (2 * k - 1) := by
              unfold schedOff at hoff_g0_eq3
              omega
            obtain ⟨j0, _, hhj0⟩ := groupOffsetAux_reach3_hit2 (by omega) hge3_g0
            have hq_s1 : (g0 + 1) * (2 * k + 1) = g0 * (2 * k + 1) + (2 * k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            have hq_s2 : (g0 + 1 + 1) * (2 * k + 1) = g0 * (2 * k + 1) + 2 * (2 * k + 1) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              omega
            rw [hq_s1] at hhj1
            rw [hq_s2] at hpat23
            exact no_pattern3 hk ⟨⟨j0, hhj0⟩, ⟨j1, hhj1⟩, hpat23⟩

theorem schedOff_bounds (k : Nat) (hk : 1 ≤ k) (g i : Nat) (hi : i < 2 * k) :
    1 ≤ schedOff k g i ∧ schedOff k g i ≤ 3 := by
  have ⟨hpre, hlast⟩ := sched_invariant k hk g
  have hlo : schedPre k g ≤ schedOff k g i := groupOffsetAux_ge k (g * (2 * k + 1)) (schedPre k g) i
  have hhi : schedOff k g i ≤ schedOff k g (2 * k - 1) :=
    groupOffsetAux_mono k (g * (2 * k + 1)) (schedPre k g) (by omega)
  omega

theorem schedOff_zero_zero (k : Nat) (hk : 1 ≤ k) : schedOff k 0 0 = 3 := by
  have hhit1 : hit k 0 0 1 := by
    left
    refine ⟨by omega, ?_, ?_⟩
    · simp only [Nat.add_zero, Nat.zero_mod]; omega
    · simp only [Nat.add_zero, Nat.zero_mod, Nat.mul_zero]
  have hhit2 : hit k 0 0 2 := by
    right
    refine ⟨by omega, ?_, ?_⟩
    · simp; omega
    · simp
  have hno3 : ¬ hit k 0 0 3 := by
    rintro (h | h)
    · rcases h with ⟨_, _, hr⟩
      simp at hr
    · rcases h with ⟨_, _, hr⟩
      simp at hr
  have h1 : hitB k 0 0 1 = true := (hitB_eq_true_iff k 0 0 1).2 hhit1
  have h2 : hitB k 0 0 2 = true := (hitB_eq_true_iff k 0 0 2).2 hhit2
  have h3 : hitB k 0 0 3 = false := (hitB_eq_false_iff k 0 0 3).2 hno3
  simp [schedOff, schedPre, groupOffsetAux, groupStepV, groupStep1, h1, h2, h3]

/-! ### 5. Exact periodicity of `schedPre`, `schedOff`, and `isFourthPos` -/

private theorem last_group_mod_identities (k : Nat) (hk : 1 ≤ k) :
    let R := (6 * k + 1) * (3 * k + 1)
    let q := (R - 1) * (2 * k + 1)
    q % (6 * k + 1) = 4 * k ∧
    q % (3 * k + 1) = k ∧
    (q + (2 * k - 1)) % (6 * k + 1) = 6 * k - 1 ∧
    (q + (2 * k - 1)) % R = R - 2 := by
  dsimp only
  have hR_ge : 28 ≤ (6 * k + 1) * (3 * k + 1) :=
    Nat.mul_le_mul (by omega : 7 ≤ 6 * k + 1) (by omega : 4 ≤ 3 * k + 1)
  have hge_c1 : 2 * k + 1 ≤ (6 * k + 1) * (3 * k + 1) :=
    Nat.le_trans (by omega : 2 * k + 1 ≤ 6 * k + 1) (Nat.le_mul_of_pos_right _ (by omega))
  have hq_decomp : ((6 * k + 1) * (3 * k + 1) - 1) * (2 * k + 1) =
      (2 * k) * ((6 * k + 1) * (3 * k + 1)) + ((6 * k + 1) * (3 * k + 1) - (2 * k + 1)) := by
    have hmul : ((6 * k + 1) * (3 * k + 1) - 1) * (2 * k + 1) + (2 * k + 1) =
        (6 * k + 1) * (3 * k + 1) * (2 * k + 1) := by
      have h1 : (((6 * k + 1) * (3 * k + 1) - 1) + 1) * (2 * k + 1) =
          ((6 * k + 1) * (3 * k + 1) - 1) * (2 * k + 1) + (2 * k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← h1, Nat.sub_add_cancel (by omega)]
    have hrhs : (6 * k + 1) * (3 * k + 1) * (2 * k + 1) =
        (2 * k) * ((6 * k + 1) * (3 * k + 1)) + (6 * k + 1) * (3 * k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((6 * k + 1) * (3 * k + 1)) (2 * k)]
    omega
  have hq_plus_decomp : ((6 * k + 1) * (3 * k + 1) - 1) * (2 * k + 1) + (2 * k - 1) =
      (2 * k) * ((6 * k + 1) * (3 * k + 1)) + ((6 * k + 1) * (3 * k + 1) - 2) := by
    omega
  have hR_sub_c1_m : (6 * k + 1) * (3 * k + 1) - (2 * k + 1) =
      (3 * k) * (6 * k + 1) + 4 * k := by
    have h : (6 * k + 1) * (3 * k + 1) = (3 * k) * (6 * k + 1) + (6 * k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (6 * k + 1) (3 * k)]
    omega
  have hR_sub_c1_h1 : (6 * k + 1) * (3 * k + 1) - (2 * k + 1) =
      (6 * k) * (3 * k + 1) + k := by
    have h : (6 * k + 1) * (3 * k + 1) = (6 * k) * (3 * k + 1) + (3 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hR_sub_2_m : (6 * k + 1) * (3 * k + 1) - 2 =
      (3 * k) * (6 * k + 1) + (6 * k - 1) := by
    have h : (6 * k + 1) * (3 * k + 1) = (3 * k) * (6 * k + 1) + (6 * k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (6 * k + 1) (3 * k)]
    omega
  have hmul_m : 2 * k * ((6 * k + 1) * (3 * k + 1)) = (2 * k * (3 * k + 1)) * (6 * k + 1) := by
    ac_rfl
  have hmul_h1 : 2 * k * ((6 * k + 1) * (3 * k + 1)) = (2 * k * (6 * k + 1)) * (3 * k + 1) := by
    ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq_decomp, hR_sub_c1_m, hmul_m]
    have heq : 2 * k * (3 * k + 1) * (6 * k + 1) + (3 * k * (6 * k + 1) + 4 * k) =
        4 * k + (2 * k * (3 * k + 1) + 3 * k) * (6 * k + 1) := by
      rw [Nat.add_mul]; omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hq_decomp, hR_sub_c1_h1, hmul_h1]
    have heq : 2 * k * (6 * k + 1) * (3 * k + 1) + (6 * k * (3 * k + 1) + k) =
        k + (2 * k * (6 * k + 1) + 6 * k) * (3 * k + 1) := by
      rw [Nat.add_mul]; omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hq_plus_decomp, hR_sub_2_m, hmul_m]
    have heq : 2 * k * (3 * k + 1) * (6 * k + 1) + (3 * k * (6 * k + 1) + (6 * k - 1)) =
        (6 * k - 1) + (2 * k * (3 * k + 1) + 3 * k) * (6 * k + 1) := by
      rw [Nat.add_mul]; omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hq_plus_decomp]
    have heq : 2 * k * ((6 * k + 1) * (3 * k + 1)) + ((6 * k + 1) * (3 * k + 1) - 2) =
        ((6 * k + 1) * (3 * k + 1) - 2) + (2 * k) * ((6 * k + 1) * (3 * k + 1)) := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- In the final group `R - 1` of a period, every slot has offset `1`. -/
theorem schedOff_last_group (k : Nat) (hk : 1 ≤ k) (i : Nat) :
    schedOff k ((6 * k + 1) * (3 * k + 1) - 1) i = 1 := by
  let R := (6 * k + 1) * (3 * k + 1)
  let q := (R - 1) * (2 * k + 1)
  have ⟨hqm, hqh1, hqpm, hqpR⟩ := last_group_mod_identities k hk
  have hR_sub2 : R - 2 = (6 * k) * (3 * k + 1) + (3 * k - 1) := by
    have hR_eq : R = (6 * k) * (3 * k + 1) + (3 * k + 1) := by
      dsimp only [R]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hhit2_3 : hit2 k q (2 * k - 1) 3 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hqpm]; omega
    · rw [hqpm]; omega
  have hhit3_2 : hit3 k q (2 * k - 1) 2 := by
    refine ⟨by omega, ?_, ?_⟩
    · change (q + (2 * k - 1)) % R % (3 * k + 1) < 3 * k
      rw [hqpR, hR_sub2]
      have hmod : (6 * k * (3 * k + 1) + (3 * k - 1)) % (3 * k + 1) = 3 * k - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    · change 3 * (2 * k - 1) + 2 =
        1 + 2 * ((q + (2 * k - 1)) % R % (3 * k + 1)) +
        if (q + (2 * k - 1)) % R / (3 * k + 1) % 2 = 0 ∧
           (q + (2 * k - 1)) % R / (3 * k + 1) ≤ 2 * ((q + (2 * k - 1)) % R % (3 * k + 1))
        then 1 else 0
      rw [hqpR, hR_sub2]
      have hmod : (6 * k * (3 * k + 1) + (3 * k - 1)) % (3 * k + 1) = 3 * k - 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (6 * k * (3 * k + 1) + (3 * k - 1)) / (3 * k + 1) = 6 * k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      rw [hmod, hdiv]
      have hnot : ¬ ((6 * k) % 2 = 0 ∧ 6 * k ≤ 2 * (3 * k - 1)) := by omega
      simp only [hnot, ↓reduceIte]
      omega
  have hpre_eq1 : schedPre k (R - 1) = 1 := by
    have ⟨hpre_cases, hlast_le3⟩ := sched_invariant k hk (R - 1)
    rcases hpre_cases with h1 | h2
    · exact h1
    · exfalso
      have hge4 : 4 ≤ schedOff k (R - 1) (2 * k - 1) := by
        unfold schedOff
        rw [h2]
        have hstep_ge : ∀ v : Nat, 2 ≤ v → v ≤ 4 → 4 ≤ groupStepV k q (2 * k - 1) v := by
          intro v hv2 hv4
          have ht2 : hitB k q (2 * k - 1) 2 = true :=
            (hitB_eq_true_iff k q (2 * k - 1) 2).2 (Or.inr hhit3_2)
          have ht3 : hitB k q (2 * k - 1) 3 = true :=
            (hitB_eq_true_iff k q (2 * k - 1) 3).2 (Or.inl hhit2_3)
          have hvcases : v = 2 ∨ v = 3 ∨ v = 4 := by omega
          rcases hvcases with rfl | rfl | rfl <;> simp [groupStepV, groupStep1, ht2, ht3]
        cases h2k : 2 * k - 1 with
        | zero =>
          unfold groupOffsetAux
          rw [← h2k]
          exact hstep_ge 2 (Nat.le_refl 2) (by omega)
        | succ prev =>
          unfold groupOffsetAux
          rw [← h2k]
          exact hstep_ge _ (groupOffsetAux_ge k q 2 prev) (groupOffsetAux_le_four k q 2 prev (by omega))
      omega
  have hno1 : ∀ j : Nat, ¬ hit k q j 1 := by
    intro j hh
    rcases hh with h2 | h3
    · have hi := h2.1
      have heq := hit2_eq hk (by omega) (by omega) h2
      change q % (6 * k + 1) = 4 * k at hqm
      rw [hqm] at heq
      omega
    · have hi := h3.1
      have ⟨_, hlo, _, _⟩ := hit3_bounds hk (by omega) (by omega) h3
      change q % (3 * k + 1) = k at hqh1
      rw [hqh1] at hlo
      omega
  unfold schedOff
  rw [hpre_eq1]
  induction i with
  | zero =>
    unfold groupOffsetAux
    exact groupStepV_eq_of_not_hit (hno1 0)
  | succ i ih =>
    unfold groupOffsetAux
    rw [ih]
    exact groupStepV_eq_of_not_hit (hno1 (i + 1))

theorem schedPre_R_eq_one (k : Nat) (hk : 1 ≤ k) :
    schedPre k ((6 * k + 1) * (3 * k + 1)) = 1 := by
  have hR_pos : 1 ≤ (6 * k + 1) * (3 * k + 1) :=
    Nat.mul_pos (by omega) (by omega)
  have hR_eq : (6 * k + 1) * (3 * k + 1) = ((6 * k + 1) * (3 * k + 1) - 1) + 1 := by omega
  rw [hR_eq]
  change max 1 (schedOff k ((6 * k + 1) * (3 * k + 1) - 1) (2 * k - 1) - 1) = 1
  rw [schedOff_last_group k hk (2 * k - 1)]
  decide

/-- `schedPre k` is purely periodic with period `R = (6 * k + 1) * (3 * k + 1)`. -/
theorem schedPre_periodic (k : Nat) (hk : 1 ≤ k) (g : Nat) :
    schedPre k (g + (6 * k + 1) * (3 * k + 1)) = schedPre k g := by
  induction g with
  | zero =>
    simpa [schedPre] using schedPre_R_eq_one k hk
  | succ g ih =>
    have hadd : g + 1 + (6 * k + 1) * (3 * k + 1) = (g + (6 * k + 1) * (3 * k + 1)) + 1 := by omega
    rw [hadd]
    unfold schedPre
    rw [ih]
    have h1 : g + (6 * k + 1) * (3 * k + 1) = g + 1 * ((6 * k + 1) * (3 * k + 1)) := by omega
    rw [h1, groupCarry_add_R]

theorem schedPre_add_mul_R (k : Nat) (hk : 1 ≤ k) (g s : Nat) :
    schedPre k (g + s * ((6 * k + 1) * (3 * k + 1))) = schedPre k g := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadd : g + (s + 1) * ((6 * k + 1) * (3 * k + 1)) =
        (g + s * ((6 * k + 1) * (3 * k + 1))) + (6 * k + 1) * (3 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, schedPre_periodic k hk, ih]

/-- `schedOff k` is purely periodic in the group index with period `R = (6 * k + 1) * (3 * k + 1)`. -/
theorem schedOff_periodic (k : Nat) (hk : 1 ≤ k) (g i : Nat) :
    schedOff k (g + (6 * k + 1) * (3 * k + 1)) i = schedOff k g i := by
  unfold schedOff
  rw [schedPre_periodic k hk g]
  have heq : (g + (6 * k + 1) * (3 * k + 1)) * (2 * k + 1) =
      g * (2 * k + 1) + (2 * k + 1) * ((6 * k + 1) * (3 * k + 1)) := by
    rw [Nat.add_mul, Nat.mul_comm ((6 * k + 1) * (3 * k + 1)) (2 * k + 1)]
  rw [heq, groupOffsetAux_add_R]

theorem schedOff_add_mul_R (k : Nat) (hk : 1 ≤ k) (g i s : Nat) :
    schedOff k (g + s * ((6 * k + 1) * (3 * k + 1))) i = schedOff k g i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadd : g + (s + 1) * ((6 * k + 1) * (3 * k + 1)) =
        (g + s * ((6 * k + 1) * (3 * k + 1))) + (6 * k + 1) * (3 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, schedOff_periodic k hk, ih]

/-- `isFourthPos k` is purely periodic with period `P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem isFourthPos_periodic (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    isFourthPos k (t + (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) ↔ isFourthPos k t := by
  have hP4 : (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) =
      (((6 * k + 1) * (3 * k + 1)) * (2 * k + 1)) * (6 * k + 1) := by
    rw [Nat.pow_two]
    ac_rfl
  unfold isFourthPos
  dsimp only
  rw [hP4, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega),
    schedOff_periodic k hk]

theorem isFourthPos_add_mul_P4 (k : Nat) (hk : 1 ≤ k) (t s : Nat) :
    isFourthPos k (t + s * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1))) ↔ isFourthPos k t := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadd : t + (s + 1) * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) =
        (t + s * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1))) +
          (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, isFourthPos_periodic k hk, ih]

/-! ### 6. Connecting `isFourthPos` to `selfBanningRow (6 * k) t = 6 * k + 3` -/

/-- The `r`-th scheduled fourth-symbol time for `n = 6 * k` (indexed from `r = 0`). -/
def fourthTime (k r : Nat) : Nat :=
  let g := r / (2 * k)
  let i := r % (2 * k)
  (g * (2 * k + 1) + i) * (6 * k + 1) + (3 * i + schedOff k g i)

theorem fourthTime_zero (k : Nat) (hk : 1 ≤ k) : fourthTime k 0 = 3 := by
  simp [fourthTime, schedOff_zero_zero k hk]

theorem fourthTime_div_mod (k r : Nat) (hk : 1 ≤ k) :
    let g := r / (2 * k)
    let i := r % (2 * k)
    fourthTime k r / (6 * k + 1) = g * (2 * k + 1) + i ∧
    fourthTime k r % (6 * k + 1) = 3 * i + schedOff k g i := by
  dsimp only
  have hi : r % (2 * k) < 2 * k := Nat.mod_lt r (by omega)
  have ⟨hlo, hhi⟩ := schedOff_bounds k hk (r / (2 * k)) (r % (2 * k)) hi
  have hrlt : 3 * (r % (2 * k)) + schedOff k (r / (2 * k)) (r % (2 * k)) < 6 * k + 1 := by omega
  unfold fourthTime
  dsimp only
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrlt, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]

theorem isFourthPos_iff_exists_fourthTime (k t : Nat) (hk : 1 ≤ k) :
    isFourthPos k t ↔ ∃ r : Nat, t = fourthTime k r := by
  constructor
  · intro ⟨hi, hr⟩
    let m := 6 * k + 1
    let q := t / m
    let g := q / (2 * k + 1)
    let i := q % (2 * k + 1)
    refine ⟨g * (2 * k) + i, ?_⟩
    have hg_eq : (g * (2 * k) + i) / (2 * k) = g := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
    have hi_eq : (g * (2 * k) + i) % (2 * k) = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hq_eq : g * (2 * k + 1) + i = q := by
      have hdm := Nat.div_add_mod q (2 * k + 1)
      rw [Nat.mul_comm] at hdm
      exact hdm
    unfold fourthTime
    dsimp only
    rw [hg_eq, hi_eq, hq_eq, ← hr]
    have hdm := Nat.div_add_mod t m
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  · rintro ⟨r, rfl⟩
    have ⟨hdiv, hmod⟩ := fourthTime_div_mod k r hk
    have hi : r % (2 * k) < 2 * k := Nat.mod_lt r (by omega)
    unfold isFourthPos
    dsimp only
    rw [hdiv, hmod]
    have hqmod : (r / (2 * k) * (2 * k + 1) + r % (2 * k)) % (2 * k + 1) = r % (2 * k) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hqdiv : (r / (2 * k) * (2 * k + 1) + r % (2 * k)) / (2 * k + 1) = r / (2 * k) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hqmod, hqdiv]
    exact ⟨hi, rfl⟩

theorem fourthTime_step_gap (k r : Nat) (hk : 1 ≤ k) :
    fourthTime k r + (6 * k + 4) ≤ fourthTime k (r + 1) := by
  let g := r / (2 * k)
  let i := r % (2 * k)
  have hi : i < 2 * k := Nat.mod_lt r (by omega)
  have hr_eq : r = g * (2 * k) + i := by
    have hdm := Nat.div_add_mod r (2 * k)
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  by_cases hlt : i + 1 < 2 * k
  · have hg1 : (r + 1) / (2 * k) = g := by
      have h1 : r + 1 = (i + 1) + g * (2 * k) := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hi1 : (r + 1) % (2 * k) = i + 1 := by
      have h1 : r + 1 = (i + 1) + g * (2 * k) := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hmono : schedOff k g i ≤ schedOff k g (i + 1) :=
      groupOffsetAux_mono k (g * (2 * k + 1)) (schedPre k g) (Nat.le_succ i)
    unfold fourthTime
    dsimp only
    change (g * (2 * k + 1) + i) * (6 * k + 1) + (3 * i + schedOff k g i) + (6 * k + 4) ≤
      ((r + 1) / (2 * k) * (2 * k + 1) + (r + 1) % (2 * k)) * (6 * k + 1) +
        (3 * ((r + 1) % (2 * k)) + schedOff k ((r + 1) / (2 * k)) ((r + 1) % (2 * k)))
    rw [hg1, hi1]
    have hrow : (g * (2 * k + 1) + (i + 1)) * (6 * k + 1) =
        (g * (2 * k + 1) + i) * (6 * k + 1) + (6 * k + 1) := by
      rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    rw [hrow]
    omega
  · have hi_last : i = 2 * k - 1 := by omega
    have hr1_eq : r + 1 = (g + 1) * (2 * k) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hg1 : (r + 1) / (2 * k) = g + 1 := by
      rw [hr1_eq, Nat.mul_div_cancel _ (by omega)]
    have hi1 : (r + 1) % (2 * k) = 0 := by
      rw [hr1_eq, Nat.mul_mod_left]
    have hcarry : schedOff k g (2 * k - 1) - 1 ≤ schedOff k (g + 1) 0 := by
      have h1 : schedPre k (g + 1) ≤ schedOff k (g + 1) 0 :=
        groupOffsetAux_ge k ((g + 1) * (2 * k + 1)) (schedPre k (g + 1)) 0
      have h2 : schedPre k (g + 1) = max 1 (schedOff k g (2 * k - 1) - 1) := rfl
      omega
    unfold fourthTime
    dsimp only
    change (g * (2 * k + 1) + i) * (6 * k + 1) + (3 * i + schedOff k g i) + (6 * k + 4) ≤
      ((r + 1) / (2 * k) * (2 * k + 1) + (r + 1) % (2 * k)) * (6 * k + 1) +
        (3 * ((r + 1) % (2 * k)) + schedOff k ((r + 1) / (2 * k)) ((r + 1) % (2 * k)))
    rw [hg1, hi1, hi_last]
    have hrow : ((g + 1) * (2 * k + 1) + 0) * (6 * k + 1) =
        (g * (2 * k + 1) + (2 * k - 1)) * (6 * k + 1) + 2 * (6 * k + 1) := by
      have h1 : (g + 1) * (2 * k + 1) + 0 = (g * (2 * k + 1) + (2 * k - 1)) + 2 := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [h1, Nat.add_mul]
    rw [hrow]
    omega

theorem fourthTime_strictMono (k : Nat) (hk : 1 ≤ k) {r1 r2 : Nat} (hlt : r1 < r2) :
    fourthTime k r1 + (6 * k + 4) ≤ fourthTime k r2 := by
  induction r2 with
  | zero => omega
  | succ r2 ih =>
    by_cases heq : r1 = r2
    · subst heq
      exact fourthTime_step_gap k r1 hk
    · have h1 := ih (by omega)
      have h2 := fourthTime_step_gap k r2 hk
      omega

theorem fourthTime_ge_mul (k r : Nat) (hk : 1 ≤ k) : r * (6 * k + 4) ≤ fourthTime k r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := fourthTime_step_gap k r hk
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem fourthTime_open (k r : Nat) (hk : 1 ≤ k) :
    ¬ ((6 * k + 1) ∣ fourthTime k r) ∧
    ¬ occ2 k (fourthTime k r / (6 * k + 1)) (fourthTime k r % (6 * k + 1)) ∧
    ¬ occ3 k (fourthTime k r / (6 * k + 1)) (fourthTime k r % (6 * k + 1)) := by
  have ⟨hdiv, hmod⟩ := fourthTime_div_mod k r hk
  let g := r / (2 * k)
  let i := r % (2 * k)
  have hi : i < 2 * k := Nat.mod_lt r (by omega)
  have ⟨hlo, hhi⟩ := schedOff_bounds k hk g i hi
  have ⟨hpre_cases, _⟩ := sched_invariant k hk g
  have hnot_hit : ¬ hit k (g * (2 * k + 1)) i (schedOff k g i) := by
    cases hi_eq : i with
    | zero =>
      have h1 : 1 ≤ schedPre k g := by omega
      have hhi' : groupStepV k (g * (2 * k + 1)) 0 (schedPre k g) ≤ 3 := by
        unfold schedOff at hhi; rw [hi_eq] at hhi; exact hhi
      exact groupStepV_not_hit h1 hhi'
    | succ i' =>
      have h1 : 1 ≤ groupOffsetAux k (g * (2 * k + 1)) (schedPre k g) i' := by
        have := groupOffsetAux_ge k (g * (2 * k + 1)) (schedPre k g) i'
        omega
      have hhi' : groupStepV k (g * (2 * k + 1)) (i' + 1)
          (groupOffsetAux k (g * (2 * k + 1)) (schedPre k g) i') ≤ 3 := by
        unfold schedOff at hhi; rw [hi_eq] at hhi; exact hhi
      exact groupStepV_not_hit h1 hhi'
  refine ⟨?_, ?_, ?_⟩
  · intro hdvd
    have h0 : fourthTime k r % (6 * k + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod] at h0
    dsimp only [g, i] at hlo
    omega
  · intro hocc
    rw [hdiv, hmod] at hocc
    exact hnot_hit (Or.inl ⟨hi, hocc⟩)
  · intro hocc
    rw [hdiv, hmod] at hocc
    exact hnot_hit (Or.inr ⟨hi, hocc⟩)

private theorem lt_fourthTime_zero_occupied (k t : Nat) (hk : 1 ≤ k) (ht : t < 3) :
    (6 * k + 1) ∣ t ∨
    occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)) ∨
    occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)) := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Or.inl (Nat.dvd_zero _)
  · right; left
    have hdiv : 1 / (6 * k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : 1 % (6 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hdiv, hmod]
    refine ⟨?_, ?_⟩
    · simp only [Nat.zero_mod]; omega
    · simp only [Nat.zero_mod]
  · right; right
    have hdiv : 2 / (6 * k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmod : 2 % (6 * k + 1) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hdiv, hmod]
    refine ⟨?_, ?_⟩
    · simp; omega
    · simp

private theorem between_fourthTime_occupied (k r t : Nat) (hk : 1 ≤ k)
    (hlo : fourthTime k r + (6 * k + 4) ≤ t) (hhi : t < fourthTime k (r + 1)) :
    (6 * k + 1) ∣ t ∨
    occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)) ∨
    occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)) := by
  let m := 6 * k + 1
  let g := r / (2 * k)
  let i := r % (2 * k)
  have hi : i < 2 * k := Nat.mod_lt r (by omega)
  have hr_eq : r = g * (2 * k) + i := by
    have hdm := Nat.div_add_mod r (2 * k)
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  by_cases hlt : i + 1 < 2 * k
  · have hg1 : (r + 1) / (2 * k) = g := by
      have h1 : r + 1 = (i + 1) + g * (2 * k) := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hi1 : (r + 1) % (2 * k) = i + 1 := by
      have h1 : r + 1 = (i + 1) + g * (2 * k) := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hlow_eq : fourthTime k r + (6 * k + 4) =
        (g * (2 * k + 1) + (i + 1)) * m + (3 * (i + 1) + schedOff k g i) := by
      unfold fourthTime
      dsimp only
      change (g * (2 * k + 1) + i) * m + (3 * i + schedOff k g i) + (6 * k + 4) = _
      have hrow : (g * (2 * k + 1) + (i + 1)) * m = (g * (2 * k + 1) + i) * m + m := by
        rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
      rw [hrow]
      omega
    have hhigh_eq : fourthTime k (r + 1) =
        (g * (2 * k + 1) + (i + 1)) * m + (3 * (i + 1) + schedOff k g (i + 1)) := by
      unfold fourthTime
      dsimp only
      rw [hg1, hi1]
    rw [hlow_eq] at hlo
    rw [hhigh_eq] at hhi
    let u := t - ((g * (2 * k + 1) + (i + 1)) * m + 3 * (i + 1))
    have hu_lo : schedOff k g i ≤ u := by omega
    have hu_hi : u < schedOff k g (i + 1) := by omega
    have ⟨_, hv1_le3⟩ := schedOff_bounds k hk g (i + 1) hlt
    have hr_lt : 3 * (i + 1) + u < m := by omega
    have ht_eq : t = (3 * (i + 1) + u) + (g * (2 * k + 1) + (i + 1)) * m := by omega
    have ht_div : t / m = g * (2 * k + 1) + (i + 1) := by
      rw [ht_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
    have ht_mod : t % m = 3 * (i + 1) + u := by
      rw [ht_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    have hhit : hit k (g * (2 * k + 1)) (i + 1) u :=
      groupStepV_between_hit (v := schedOff k g i) (u := u) hu_lo hu_hi
    change m ∣ t ∨ occ2 k (t / m) (t % m) ∨ occ3 k (t / m) (t % m)
    rw [ht_div, ht_mod]
    rcases hhit with h2 | h3
    · exact Or.inr (Or.inl h2.2)
    · exact Or.inr (Or.inr h3.2)
  · have hi_last : i = 2 * k - 1 := by omega
    have hr1_eq : r + 1 = (g + 1) * (2 * k) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hg1 : (r + 1) / (2 * k) = g + 1 := by
      rw [hr1_eq, Nat.mul_div_cancel _ (by omega)]
    have hi1 : (r + 1) % (2 * k) = 0 := by
      rw [hr1_eq, Nat.mul_mod_left]
    have ⟨hvlast_lo, hvlast_hi⟩ := schedOff_bounds k hk g (2 * k - 1) (by omega)
    have hlow_eq : fourthTime k r + (6 * k + 4) =
        ((g + 1) * (2 * k + 1)) * m + (schedOff k g (2 * k - 1) - 1) := by
      unfold fourthTime
      dsimp only
      have hrow : ((g + 1) * (2 * k + 1)) * m =
          (g * (2 * k + 1) + (2 * k - 1)) * m + 2 * m := by
        have h1 : (g + 1) * (2 * k + 1) = (g * (2 * k + 1) + (2 * k - 1)) + 2 := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [h1, Nat.add_mul]
      change (g * (2 * k + 1) + i) * m + (3 * i + schedOff k g i) + (6 * k + 4) = _
      rw [hi_last, hrow]
      omega
    have hhigh_eq : fourthTime k (r + 1) =
        ((g + 1) * (2 * k + 1)) * m + schedOff k (g + 1) 0 := by
      unfold fourthTime
      dsimp only
      rw [hg1, hi1]
      simp [m]
    rw [hlow_eq] at hlo
    rw [hhigh_eq] at hhi
    let u := t - ((g + 1) * (2 * k + 1)) * m
    have hu_lo : schedOff k g (2 * k - 1) - 1 ≤ u := by omega
    have hu_hi : u < schedOff k (g + 1) 0 := by omega
    have ⟨_, hv0_le3⟩ := schedOff_bounds k hk (g + 1) 0 (by omega)
    have hu_lt_m : u < m := by omega
    have ht_eq : t = u + ((g + 1) * (2 * k + 1)) * m := by omega
    change m ∣ t ∨ occ2 k (t / m) (t % m) ∨ occ3 k (t / m) (t % m)
    by_cases hu0 : u = 0
    · left
      rw [ht_eq, hu0, Nat.zero_add]
      exact Nat.dvd_mul_left m _
    · have hpre_le : schedPre k (g + 1) ≤ u := by
        have hp : schedPre k (g + 1) = max 1 (schedOff k g (2 * k - 1) - 1) := rfl
        omega
      have ht_div : t / m = (g + 1) * (2 * k + 1) := by
        rw [ht_eq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu_lt_m, Nat.zero_add]
      have ht_mod : t % m = u := by
        rw [ht_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt_m]
      have hhit : hit k ((g + 1) * (2 * k + 1)) 0 u :=
        groupStepV_between_hit (v := schedPre k (g + 1)) (u := u) hpre_le hu_hi
      rw [ht_div, ht_mod]
      rcases hhit with h2 | h3
      · right; left; simpa using h2.2
      · right; right; simpa using h3.2

private theorem exists_fourthTime_bracket (k t : Nat) (hk : 1 ≤ k) (hge : fourthTime k 0 ≤ t) :
    ∃ r : Nat, fourthTime k r ≤ t ∧ t < fourthTime k (r + 1) := by
  have haux : ∀ bound : Nat, t < fourthTime k bound →
      ∃ r : Nat, fourthTime k r ≤ t ∧ t < fourthTime k (r + 1) := by
    intro bound
    induction bound with
    | zero => intro hlt; omega
    | succ bound ih =>
      intro hlt
      by_cases hle : fourthTime k bound ≤ t
      · exact ⟨bound, hle, hlt⟩
      · exact ih (by omega)
  have hbound : t < fourthTime k (t + 1) := by
    have hmul := fourthTime_ge_mul k (t + 1) hk
    have h1 : (t + 1) * 1 ≤ (t + 1) * (6 * k + 4) := Nat.mul_le_mul_left (t + 1) (by omega)
    omega
  exact haux (t + 1) hbound

/-- Exact characterization of the fourth symbol `6 * k + 3` in row `6 * k`, given the
characterizations of the first three symbols `6 * k`, `6 * k + 1`, `6 * k + 2`. -/
theorem fourth_symbol_iff_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (t : Nat) :
    selfBanningRow (6 * k) t = 6 * k + 3 ↔ isFourthPos k t := by
  refine Nat.strongRecOn (motive := fun t =>
    selfBanningRow (6 * k) t = 6 * k + 3 ↔ isFourthPos k t) t ?_
  intro t ih
  have ⟨hge, hnotban, hltban⟩ := selfBanningRow_spec (6 * k) t
  constructor
  · intro ha4
    by_cases hpos : isFourthPos k t
    · exact hpos
    · exfalso
      by_cases hlt3 : t < 3
      · rcases lt_fourthTime_zero_occupied k t hk hlt3 with ho1 | ho2 | ho3
        · have := (h1 t).2 ho1; omega
        · have := (h2 t).2 ho2; omega
        · have := (h3 t).2 ho3; omega
      · have hge0 : fourthTime k 0 ≤ t := by rw [fourthTime_zero k hk]; omega
        obtain ⟨r, hlo, hhi⟩ := exists_fourthTime_bracket k t hk hge0
        have hne : fourthTime k r ≠ t := by
          intro heq
          exact hpos ((isFourthPos_iff_exists_fourthTime k t hk).2 ⟨r, heq.symm⟩)
        have hlt : fourthTime k r < t := by omega
        by_cases hgap : t < fourthTime k r + (6 * k + 4)
        · have hs : selfBanningRow (6 * k) (fourthTime k r) = 6 * k + 3 :=
            (ih (fourthTime k r) hlt).2 ((isFourthPos_iff_exists_fourthTime k _ hk).2 ⟨r, rfl⟩)
          have hban : IsBanned (selfBanningRow (6 * k)) t (6 * k + 3) :=
            ⟨fourthTime k r, hlt, by omega, hs⟩
          rw [← ha4] at hban
          exact hnotban hban
        · rcases between_fourthTime_occupied k r t hk (by omega) hhi with ho1 | ho2 | ho3
          · have := (h1 t).2 ho1; omega
          · have := (h2 t).2 ho2; omega
          · have := (h3 t).2 ho3; omega
  · intro hpos
    obtain ⟨r, rfl⟩ := (isFourthPos_iff_exists_fourthTime k t hk).1 hpos
    have ⟨hn1, hn2, hn3⟩ := fourthTime_open k r hk
    have ha_ne1 : selfBanningRow (6 * k) (fourthTime k r) ≠ 6 * k := by
      intro h; exact hn1 ((h1 _).1 h)
    have ha_ne2 : selfBanningRow (6 * k) (fourthTime k r) ≠ 6 * k + 1 := by
      intro h; exact hn2 ((h2 _).1 h)
    have ha_ne3 : selfBanningRow (6 * k) (fourthTime k r) ≠ 6 * k + 2 := by
      intro h; exact hn3 ((h3 _).1 h)
    have hnb4 : ¬ IsBanned (selfBanningRow (6 * k)) (fourthTime k r) (6 * k + 3) := by
      rintro ⟨s, hst, hdist, hs⟩
      have hpos_s : isFourthPos k s := (ih s hst).1 hs
      obtain ⟨r', rfl⟩ := (isFourthPos_iff_exists_fourthTime k s hk).1 hpos_s
      have hrlt : r' < r := by
        rcases Nat.lt_trichotomy r' r with hlt | rfl | hgt
        · exact hlt
        · exact False.elim (Nat.lt_irrefl _ hst)
        · have := fourthTime_strictMono k hk hgt; omega
      have hgap := fourthTime_strictMono k hk hrlt
      omega
    by_cases hgt : 6 * k + 3 < selfBanningRow (6 * k) (fourthTime k r)
    · exact False.elim (hnb4 (hltban (6 * k + 3) (by omega) hgt))
    · omega

/-! ### 7. Pure periodicity and exact least eventual period `P₄` of `rowProj (6 * k) 4` -/

/-- The 4-symbol projection `rowProj (6 * k) 4` is purely periodic with period
`P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem rowProj_four_periodic_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (t : Nat) :
    rowProj (6 * k) 4 (t + (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) =
      rowProj (6 * k) 4 t := by
  let P4 := (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)
  have hP4_m : P4 = (((6 * k + 1) * (3 * k + 1)) * (2 * k + 1)) * (6 * k + 1) := by
    dsimp only [P4]
    rw [Nat.pow_two]
    ac_rfl
  have h1p : selfBanningRow (6 * k) (t + P4) = 6 * k ↔ selfBanningRow (6 * k) t = 6 * k := by
    rw [h1, h1, hP4_m]
    exact Nat.dvd_add_left (Nat.dvd_mul_left (6 * k + 1) _)
  have h2p : selfBanningRow (6 * k) (t + P4) = 6 * k + 1 ↔ selfBanningRow (6 * k) t = 6 * k + 1 := by
    rw [h2, h2, hP4_m, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
    have hmul : (6 * k + 1) * (3 * k + 1) * (2 * k + 1) =
        (2 * k + 1) * ((6 * k + 1) * (3 * k + 1)) := by rw [Nat.mul_comm]
    rw [hmul]
    exact occ2_add_R k (t / (6 * k + 1)) (t % (6 * k + 1)) (2 * k + 1)
  have h3p : selfBanningRow (6 * k) (t + P4) = 6 * k + 2 ↔ selfBanningRow (6 * k) t = 6 * k + 2 := by
    rw [h3, h3, hP4_m, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right]
    have hmul : (6 * k + 1) * (3 * k + 1) * (2 * k + 1) =
        (2 * k + 1) * ((6 * k + 1) * (3 * k + 1)) := by rw [Nat.mul_comm]
    rw [hmul]
    exact occ3_add_R k (t / (6 * k + 1)) (t % (6 * k + 1)) (2 * k + 1)
  have h4p : selfBanningRow (6 * k) (t + P4) = 6 * k + 3 ↔ selfBanningRow (6 * k) t = 6 * k + 3 := by
    rw [fourth_symbol_iff_of_lower k hk h1 h2 h3, fourth_symbol_iff_of_lower k hk h1 h2 h3]
    exact isFourthPos_periodic k hk t
  have hge_t : 6 * k ≤ selfBanningRow (6 * k) t := (selfBanningRow_spec (6 * k) t).1
  have hge_tp : 6 * k ≤ selfBanningRow (6 * k) (t + P4) := (selfBanningRow_spec (6 * k) (t + P4)).1
  change rowProj (6 * k) 4 (t + P4) = rowProj (6 * k) 4 t
  unfold rowProj
  by_cases c0 : selfBanningRow (6 * k) t = 6 * k
  · have c0' := h1p.2 c0; simp [c0, c0']
  · by_cases c1 : selfBanningRow (6 * k) t = 6 * k + 1
    · have c1' := h2p.2 c1; simp [c1, c1']
    · by_cases c2 : selfBanningRow (6 * k) t = 6 * k + 2
      · have c2' := h3p.2 c2; simp [c2, c2']
      · by_cases c3 : selfBanningRow (6 * k) t = 6 * k + 3
        · have c3' := h4p.2 c3; simp [c3, c3']
        · have hnot0 : selfBanningRow (6 * k) (t + P4) ≠ 6 * k := fun h => c0 (h1p.1 h)
          have hnot1 : selfBanningRow (6 * k) (t + P4) ≠ 6 * k + 1 := fun h => c1 (h2p.1 h)
          have hnot2 : selfBanningRow (6 * k) (t + P4) ≠ 6 * k + 2 := fun h => c2 (h3p.1 h)
          have hnot3 : selfBanningRow (6 * k) (t + P4) ≠ 6 * k + 3 := fun h => c3 (h4p.1 h)
          have hge4 : ¬ (selfBanningRow (6 * k) t < 6 * k + 4) := by omega
          have hge4' : ¬ (selfBanningRow (6 * k) (t + P4) < 6 * k + 4) := by omega
          simp [hge4, hge4']

private theorem rowProj_four_add_mul_P4 (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (t s : Nat) :
    rowProj (6 * k) 4 (t + s * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1))) =
      rowProj (6 * k) 4 t := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadd : t + (s + 1) * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) =
        (t + s * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1))) +
          (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hadd, rowProj_four_periodic_of_lower k hk h1 h2 h3, ih]

private theorem coprime_sixk1_threek1 (k : Nat) : Nat.Coprime (6 * k + 1) (3 * k + 1) := by
  rw [Nat.Coprime]
  have hd1 : Nat.gcd (6 * k + 1) (3 * k + 1) ∣ 6 * k + 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (6 * k + 1) (3 * k + 1) ∣ 3 * k + 1 := Nat.gcd_dvd_right _ _
  have hd2' : Nat.gcd (6 * k + 1) (3 * k + 1) ∣ 2 * (3 * k + 1) := Nat.dvd_mul_left_of_dvd hd2 2
  have hdsub : Nat.gcd (6 * k + 1) (3 * k + 1) ∣ 2 * (3 * k + 1) - (6 * k + 1) :=
    Nat.dvd_sub hd2' hd1
  have h1 : 2 * (3 * k + 1) - (6 * k + 1) = 1 := by omega
  rw [h1] at hdsub
  exact Nat.eq_one_of_dvd_one hdsub

private theorem coprime_sixk1_twok1 (k : Nat) : Nat.Coprime (6 * k + 1) (2 * k + 1) := by
  rw [Nat.Coprime]
  let d := Nat.gcd (6 * k + 1) (2 * k + 1)
  have hd1 : d ∣ 6 * k + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
  have hd2' : d ∣ 3 * (2 * k + 1) := Nat.dvd_mul_left_of_dvd hd2 3
  have hdsub : d ∣ 3 * (2 * k + 1) - (6 * k + 1) := Nat.dvd_sub hd2' hd1
  have h2 : 3 * (2 * k + 1) - (6 * k + 1) = 2 := by omega
  rw [h2] at hdsub
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * k + 1) (by omega)
  have hd_le : d ≤ 2 := Nat.le_of_dvd (by omega) hdsub
  by_cases hdeq2 : d = 2
  · rw [hdeq2] at hd2
    rcases hd2 with ⟨q, hq⟩
    omega
  · change d = 1; omega

private theorem coprime_threek1_twok1 (k : Nat) : Nat.Coprime (3 * k + 1) (2 * k + 1) := by
  rw [Nat.Coprime]
  let d := Nat.gcd (3 * k + 1) (2 * k + 1)
  have hd1 : d ∣ 3 * k + 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
  have hd1' : d ∣ 2 * (3 * k + 1) := Nat.dvd_mul_left_of_dvd hd1 2
  have hd2' : d ∣ 3 * (2 * k + 1) := Nat.dvd_mul_left_of_dvd hd2 3
  have hdsub : d ∣ 3 * (2 * k + 1) - 2 * (3 * k + 1) := Nat.dvd_sub hd2' hd1'
  have h1 : 3 * (2 * k + 1) - 2 * (3 * k + 1) = 1 := by omega
  rw [h1] at hdsub
  exact Nat.eq_one_of_dvd_one hdsub

/-- Every eventual period `L` of `rowProj (6 * k) 4` is divisible by
`P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem rowProj_four_period_dvd_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    {L : Nat} (hL : IsEventualPeriod (rowProj (6 * k) 4) L) :
    (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) ∣ L := by
  rcases hL with ⟨T, hLpos, hLfrom⟩
  let P4 := (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)
  have hP4_pos : 1 ≤ P4 := by
    dsimp only [P4]
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hLpure : ∀ t : Nat, rowProj (6 * k) 4 (t + L) = rowProj (6 * k) 4 t := by
    intro t
    have hTle : T ≤ t + T * P4 := by
      have h1 : T * 1 ≤ T * P4 := Nat.mul_le_mul_left T hP4_pos
      omega
    have hshift1 := rowProj_four_add_mul_P4 k hk h1 h2 h3 (t + L) T
    have hshift2 := rowProj_four_add_mul_P4 k hk h1 h2 h3 t T
    have heq : t + L + T * P4 = (t + T * P4) + L := by omega
    change rowProj (6 * k) 4 (t + L + T * P4) = rowProj (6 * k) 4 (t + L) at hshift1
    change rowProj (6 * k) 4 (t + T * P4) = rowProj (6 * k) 4 t at hshift2
    rw [← hshift1, heq, hLfrom (t + T * P4) hTle, hshift2]
  have hval_iff : ∀ t v : Nat, 6 * k ≤ v → v < 6 * k + 4 →
      (rowProj (6 * k) 4 t = v ↔ selfBanningRow (6 * k) t = v) := by
    intro t v hv1 hv2
    unfold rowProj
    by_cases hlt : selfBanningRow (6 * k) t < 6 * k + 4
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h0; omega
      · intro heq; omega
  -- 1. `(6 * k + 1) ∣ L`
  have hm_dvd_L : (6 * k + 1) ∣ L := by
    have h0 : rowProj (6 * k) 4 0 = 6 * k :=
      (hval_iff 0 (6 * k) (Nat.le_refl _) (by omega)).2 ((h1 0).2 (Nat.dvd_zero _))
    have hL0 : rowProj (6 * k) 4 L = 6 * k := by
      have := hLpure 0
      simpa [Nat.zero_add, h0] using this
    exact (h1 L).1 ((hval_iff L (6 * k) (Nat.le_refl _) (by omega)).1 hL0)
  rcases hm_dvd_L with ⟨Q, hLQ⟩
  -- 2. `(6 * k + 1) ∣ Q` (using empty Symbol-2 row `q = 6 * k`)
  have hm_dvd_Q : (6 * k + 1) ∣ Q := by
    by_cases hdvd : (6 * k + 1) ∣ Q
    · exact hdvd
    · exfalso
      have hmod_lt : (6 * k + Q) % (6 * k + 1) < 6 * k := by
        have hqmod : Q % (6 * k + 1) ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hqlt : Q % (6 * k + 1) < 6 * k + 1 := Nat.mod_lt Q (by omega)
        rw [Nat.add_comm, add_mod_eq]
        rcases mod_add_cases hqlt (by omega : 6 * k < 6 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
      let r := 1 + (6 * k + Q) % (6 * k + 1)
      have hr_lt : r < 6 * k + 1 := by omega
      let t0 := (6 * k) * (6 * k + 1) + r
      have ht0_plus : t0 + L = (6 * k + Q) * (6 * k + 1) + r := by
        dsimp only [t0]
        rw [hLQ, Nat.mul_comm (6 * k + 1) Q, Nat.add_mul]
        omega
      have hocc_tL : occ2 k ((t0 + L) / (6 * k + 1)) ((t0 + L) % (6 * k + 1)) := by
        rw [ht0_plus]
        have hdiv : ((6 * k + Q) * (6 * k + 1) + r) / (6 * k + 1) = 6 * k + Q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        have hmod : ((6 * k + Q) * (6 * k + 1) + r) % (6 * k + 1) = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rw [hdiv, hmod]
        exact ⟨hmod_lt, rfl⟩
      have hproj_tL : rowProj (6 * k) 4 (t0 + L) = 6 * k + 1 :=
        (hval_iff _ (6 * k + 1) (by omega) (by omega)).2 ((h2 _).2 hocc_tL)
      rw [hLpure t0] at hproj_tL
      have hocc_t0 : occ2 k (t0 / (6 * k + 1)) (t0 % (6 * k + 1)) :=
        (h2 t0).1 ((hval_iff t0 (6 * k + 1) (by omega) (by omega)).1 hproj_tL)
      have hdiv0 : t0 / (6 * k + 1) = 6 * k := by
        dsimp only [t0]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      rw [hdiv0] at hocc_t0
      have hlt0 := hocc_t0.1
      rw [Nat.mod_eq_of_lt (by omega)] at hlt0
      omega
  -- 3. `(3 * k + 1) ∣ Q` (using empty Symbol-3 row `q = 3 * k`)
  have hh1_dvd_Q : (3 * k + 1) ∣ Q := by
    by_cases hdvd : (3 * k + 1) ∣ Q
    · exact hdvd
    · exfalso
      have hmod_lt : (3 * k + Q) % (3 * k + 1) < 3 * k := by
        have hqmod : Q % (3 * k + 1) ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hqlt : Q % (3 * k + 1) < 3 * k + 1 := Nat.mod_lt Q (by omega)
        rw [Nat.add_comm, add_mod_eq]
        rcases mod_add_cases hqlt (by omega : 3 * k < 3 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
      let qR := (3 * k + Q) % ((6 * k + 1) * (3 * k + 1))
      let b := qR / (3 * k + 1)
      let j := qR % (3 * k + 1)
      have hj_eq : j = (3 * k + Q) % (3 * k + 1) :=
        Nat.mod_mod_of_dvd (3 * k + Q) (Nat.dvd_mul_left (3 * k + 1) (6 * k + 1))
      have hj_lt : j < 3 * k := hj_eq ▸ hmod_lt
      let r := 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0
      have hr_lt : r < 6 * k + 1 := by
        dsimp only [r]
        split <;> omega
      let t0 := (3 * k) * (6 * k + 1) + r
      have ht0_plus : t0 + L = (3 * k + Q) * (6 * k + 1) + r := by
        dsimp only [t0]
        rw [hLQ, Nat.mul_comm (6 * k + 1) Q, Nat.add_mul]
        omega
      have hocc_tL : occ3 k ((t0 + L) / (6 * k + 1)) ((t0 + L) % (6 * k + 1)) := by
        rw [ht0_plus]
        have hdiv : ((3 * k + Q) * (6 * k + 1) + r) / (6 * k + 1) = 3 * k + Q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        have hmod : ((3 * k + Q) * (6 * k + 1) + r) % (6 * k + 1) = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rw [hdiv, hmod]
        exact ⟨hj_lt, rfl⟩
      have hproj_tL : rowProj (6 * k) 4 (t0 + L) = 6 * k + 2 :=
        (hval_iff _ (6 * k + 2) (by omega) (by omega)).2 ((h3 _).2 hocc_tL)
      rw [hLpure t0] at hproj_tL
      have hocc_t0 : occ3 k (t0 / (6 * k + 1)) (t0 % (6 * k + 1)) :=
        (h3 t0).1 ((hval_iff t0 (6 * k + 2) (by omega) (by omega)).1 hproj_tL)
      have hdiv0 : t0 / (6 * k + 1) = 3 * k := by
        dsimp only [t0]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      rw [hdiv0] at hocc_t0
      have hlt0 := hocc_t0.1
      rw [Nat.mod_mod_of_dvd (3 * k) (Nat.dvd_mul_left (3 * k + 1) (6 * k + 1)),
        Nat.mod_eq_of_lt (by omega)] at hlt0
      omega
  -- 4. `(2 * k + 1) ∣ Q` (using empty Symbol-4 separator row `q = 2 * k`)
  have hc1_dvd_Q : (2 * k + 1) ∣ Q := by
    by_cases hdvd : (2 * k + 1) ∣ Q
    · exact hdvd
    · exfalso
      have hmod_lt : (2 * k + Q) % (2 * k + 1) < 2 * k := by
        have hqmod : Q % (2 * k + 1) ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hqlt : Q % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt Q (by omega)
        rw [Nat.add_comm, add_mod_eq]
        rcases mod_add_cases hqlt (by omega : 2 * k < 2 * k + 1) with ⟨_, heq⟩ | ⟨_, heq⟩ <;> omega
      let i := (2 * k + Q) % (2 * k + 1)
      let g := (2 * k + Q) / (2 * k + 1)
      have ⟨_, hoff_le3⟩ := schedOff_bounds k hk g i hmod_lt
      let r := 3 * i + schedOff k g i
      have hr_lt : r < 6 * k + 1 := by omega
      let t0 := (2 * k) * (6 * k + 1) + r
      have ht0_plus : t0 + L = (2 * k + Q) * (6 * k + 1) + r := by
        dsimp only [t0]
        rw [hLQ, Nat.mul_comm (6 * k + 1) Q, Nat.add_mul]
        omega
      have hpos_tL : isFourthPos k (t0 + L) := by
        unfold isFourthPos
        dsimp only
        rw [ht0_plus]
        have hdiv : ((2 * k + Q) * (6 * k + 1) + r) / (6 * k + 1) = 2 * k + Q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        have hmod : ((2 * k + Q) * (6 * k + 1) + r) % (6 * k + 1) = r := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rw [hdiv, hmod]
        exact ⟨hmod_lt, rfl⟩
      have hproj_tL : rowProj (6 * k) 4 (t0 + L) = 6 * k + 3 :=
        (hval_iff _ (6 * k + 3) (by omega) (by omega)).2
          ((fourth_symbol_iff_of_lower k hk h1 h2 h3 _).2 hpos_tL)
      rw [hLpure t0] at hproj_tL
      have hpos_t0 : isFourthPos k t0 :=
        (fourth_symbol_iff_of_lower k hk h1 h2 h3 t0).1
          ((hval_iff t0 (6 * k + 3) (by omega) (by omega)).1 hproj_tL)
      have hdiv0 : t0 / (6 * k + 1) = 2 * k := by
        dsimp only [t0]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hlt0 := hpos_t0.1
      rw [hdiv0, Nat.mod_eq_of_lt (by omega)] at hlt0
      omega
  -- Combine pairwise coprime divisors `m`, `h1`, `c1` of `Q`
  have hmh1_dvd_Q : (6 * k + 1) * (3 * k + 1) ∣ Q :=
    (coprime_sixk1_threek1 k).mul_dvd_of_dvd_of_dvd hm_dvd_Q hh1_dvd_Q
  have hcop_mh1_c1 : Nat.Coprime ((6 * k + 1) * (3 * k + 1)) (2 * k + 1) :=
    (coprime_sixk1_twok1 k).mul_left (coprime_threek1_twok1 k)
  have hmh1c1_dvd_Q : ((6 * k + 1) * (3 * k + 1)) * (2 * k + 1) ∣ Q :=
    hcop_mh1_c1.mul_dvd_of_dvd_of_dvd hmh1_dvd_Q hc1_dvd_Q
  rcases hmh1c1_dvd_Q with ⟨s, hQs⟩
  refine ⟨s, ?_⟩
  rw [hLQ, hQs, Nat.pow_two]
  ac_rfl

/-- Exact least eventual period of `rowProj (6 * k) 4` is
`P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem rowProj_four_least_period_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1))) :
    IsLeastEventualPeriod (rowProj (6 * k) 4) ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) := by
  refine ⟨⟨0, ?_, fun t _ => rowProj_four_periodic_of_lower k hk h1 h2 h3 t⟩, ?_⟩
  · rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  · intro L' hL'
    have hL'pos : 0 < L' := by
      rcases hL' with ⟨_, hpos, _⟩
      exact hpos
    exact Nat.le_of_dvd hL'pos (rowProj_four_period_dvd_of_lower k hk h1 h2 h3 hL')

/-- Every aligned periodic multiple `Q` of row `6 * k` is divisible by
`P₄ = (6 * k + 1)^2 * (3 * k + 1) * (2 * k + 1)`. -/
theorem alignedMultiple_four_dvd_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    {Q : Nat} (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) :
    (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) ∣ Q := by
  rcases hQ with ⟨L, _, hLQ, hLpos, hLfrom⟩
  have hprojL : IsEventualPeriod (rowProj (6 * k) 4) L := by
    refine ⟨Q, hLpos, fun t ht => ?_⟩
    unfold rowProj
    rw [hLfrom t ht]
  exact Nat.dvd_trans (rowProj_four_period_dvd_of_lower k hk h1 h2 h3 hprojL) hLQ

/-- Every aligned periodic multiple `Q` of row `6 * k` agrees with the opening run on
`i ∈ {0, 1, 2, 3}`. -/
theorem alignedMultiple_opening_four_of_lower (k : Nat) (hk : 1 ≤ k)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    {Q : Nat} (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q)
    {i : Nat} (hi : i < 4) :
    selfBanningRow (6 * k) (Q + i) = selfBanningRow (6 * k) i := by
  obtain ⟨s, hQs⟩ := alignedMultiple_four_dvd_of_lower k hk h1 h2 h3 hQ
  have hproj : rowProj (6 * k) 4 (Q + i) = rowProj (6 * k) 4 i := by
    have heq : Q + i = i + s * ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) := by
      rw [hQs, Nat.mul_comm, Nat.add_comm]
    rw [heq]
    exact rowProj_four_add_mul_P4 k hk h1 h2 h3 i s
  have hopen_val : selfBanningRow (6 * k) i = 6 * k + i := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (h1 0).2 (Nat.dvd_zero _)
    · apply (h2 1).2
      have hdiv : 1 / (6 * k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : 1 % (6 * k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod]
      refine ⟨?_, ?_⟩
      · simp only [Nat.zero_mod]; omega
      · simp only [Nat.zero_mod]
    · apply (h3 2).2
      have hdiv : 2 / (6 * k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : 2 % (6 * k + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod]
      refine ⟨?_, ?_⟩
      · simp; omega
      · simp
    · exact (fourth_symbol_iff_of_lower k hk h1 h2 h3 3).2
        ((isFourthPos_iff_exists_fourthTime k 3 hk).2 ⟨0, (fourthTime_zero k hk).symm⟩)
  unfold rowProj at hproj
  rw [hopen_val] at hproj ⊢
  have hlt_i : 6 * k + i < 6 * k + 4 := by omega
  simp only [hlt_i, ↓reduceIte] at hproj
  split at hproj
  · exact hproj
  · omega

/-! ### 8. Fifth-symbol exclusion for `n ≡ 6 (mod 12)` (odd `k ≥ 1`) -/

private theorem sub_mod_of_dvd {M d a : Nat} (hdvd : d ∣ M) (hle : a ≤ M) (ha : 0 < a) (had : a < d) :
    (M - a) % d = d - a := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 1 ≤ q := by
    cases q with
    | zero => omega
    | succ _ => omega
  have hmul : d * q = d + (q - 1) * d := by
    have h1 : d * ((q - 1) + 1) = d * (q - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.sub_add_cancel hq] at h1
    rw [h1, Nat.mul_comm d (q - 1), Nat.add_comm]
  have heq : d * q - a = (d - a) + (q - 1) * d := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem sub_mod_of_dvd_two {M d a : Nat} (hdvd : d ∣ M) (hle : a ≤ M)
    (ha1 : d < a) (ha2 : a < 2 * d) :
    (M - a) % d = 2 * d - a := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : 2 ≤ q := by
    cases q with
    | zero => omega
    | succ q1 =>
      cases q1 with
      | zero => omega
      | succ _ => omega
  have hmul : d * q = 2 * d + (q - 2) * d := by
    have h1 : d * ((q - 2) + 2) = d * (q - 2) + d * 2 := Nat.mul_add d (q - 2) 2
    rw [Nat.sub_add_cancel hq] at h1
    rw [h1, Nat.mul_comm d (q - 2), Nat.mul_comm d 2, Nat.add_comm]
  have heq : d * q - a = (2 * d - a) + (q - 2) * d := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem sub_mod_of_dvd_zero {M d a : Nat} (hdvd : d ∣ M) (ha : d ∣ a) :
    (M - a) % d = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd ha)

private theorem occ3_before_multiple_part1 {k t0 j : Nat} (hk : 1 ≤ k)
    (hR : (6 * k + 1) * (3 * k + 1) ∣ t0 / (6 * k + 1))
    (hm : (6 * k + 1) ∣ t0)
    (ht0 : (3 * k + 2) * (6 * k + 5) ≤ t0)
    (hj1 : 1 ≤ j) (hjh : j ≤ 3 * k) :
    occ3 k ((t0 - j * (6 * k + 3)) / (6 * k + 1)) ((t0 - j * (6 * k + 3)) % (6 * k + 1)) := by
  let m := 6 * k + 1
  let R := m * (3 * k + 1)
  have ht0_eq : t0 = (t0 / m) * m := by
    have hdm := Nat.div_add_mod t0 m
    have h0 : t0 % m = 0 := Nat.mod_eq_zero_of_dvd hm
    rw [h0, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hq_ge : j + 1 ≤ t0 / m := by
    have h1 : (j + 1) * m ≤ t0 := by
      have h2 : j * (6 * k + 3) + m ≤ (3 * k + 2) * (6 * k + 5) := by
        have h3 : j * (6 * k + 3) ≤ (3 * k) * (6 * k + 3) := Nat.mul_le_mul_right _ hjh
        have h4 : (3 * k) * (6 * k + 3) + (6 * k + 1) ≤ (3 * k + 2) * (6 * k + 5) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        omega
      have h5 : (j + 1) * m ≤ j * (6 * k + 3) + m := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left j (by omega)) m
      omega
    rw [ht0_eq] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hr_lt : m - 2 * j < m := by omega
  have hdecomp : t0 - j * (6 * k + 3) = (m - 2 * j) + (t0 / m - (j + 1)) * m := by
    have h1 : (t0 / m - (j + 1)) * m + (j + 1) * m = t0 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge, ← ht0_eq]
    have h2 : j * (6 * k + 3) = j * m + 2 * j := by
      have : 6 * k + 3 = m + 2 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm j 2]
    have h3 : (j + 1) * m = j * m + m := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (t0 - j * (6 * k + 3)) / m = t0 / m - (j + 1) := by
    rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
  have hmod : (t0 - j * (6 * k + 3)) % m = m - 2 * j := by
    rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  change occ3 k ((t0 - j * (6 * k + 3)) / m) ((t0 - j * (6 * k + 3)) % m)
  rw [hdiv, hmod]
  have hj1_lt_R : j + 1 < R := by
    have h1 : j + 1 ≤ 3 * k + 1 := by omega
    have h2 : 1 * (3 * k + 1) < m * (3 * k + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hqR : (t0 / m - (j + 1)) % R = R - (j + 1) :=
    sub_mod_of_dvd hR hq_ge (by omega) hj1_lt_R
  have hR_sub : R - (j + 1) = (3 * k - j) + (6 * k) * (3 * k + 1) := by
    have h1 : R = (6 * k) * (3 * k + 1) + (3 * k + 1) := by
      dsimp only [R, m]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold occ3
  dsimp only
  change (t0 / m - (j + 1)) % R % (3 * k + 1) < 3 * k ∧
    m - 2 * j = 1 + 2 * ((t0 / m - (j + 1)) % R % (3 * k + 1)) +
      if (t0 / m - (j + 1)) % R / (3 * k + 1) % 2 = 0 ∧
         (t0 / m - (j + 1)) % R / (3 * k + 1) ≤ 2 * ((t0 / m - (j + 1)) % R % (3 * k + 1))
      then 1 else 0
  rw [hqR, hR_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hnot : ¬ ((6 * k) % 2 = 0 ∧ 6 * k ≤ 2 * (3 * k - j)) := by omega
  simp only [hnot, ↓reduceIte]
  omega

private theorem mul_add_expand (a b c d : Nat) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

private theorem occ3_before_multiple_part2 {k t0 s : Nat} (hk : 1 ≤ k)
    (hR : (6 * k + 1) * (3 * k + 1) ∣ t0 / (6 * k + 1))
    (hm : (6 * k + 1) ∣ t0)
    (ht0 : (3 * k + 2) * (6 * k + 5) ≤ t0)
    (hs : s ≤ 2) :
    occ3 k ((t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) / (6 * k + 1))
           ((t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) % (6 * k + 1)) := by
  let m := 6 * k + 1
  let R := m * (3 * k + 1)
  have ht0_eq : t0 = (t0 / m) * m := by
    have hdm := Nat.div_add_mod t0 m
    have h0 : t0 % m = 0 := Nat.mod_eq_zero_of_dvd hm
    rw [h0, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hsum_eq : (3 * k + 1 + s) * (6 * k + 3) + 1 =
      (3 * k + 3 + s) * m - (6 * k - 1 - 2 * s) := by
    have h1 : (3 * k + 1 + s) * (6 * k + 3) = (3 * k + 1 + s) * m + 2 * (3 * k + 1 + s) := by
      have : 6 * k + 3 = m + 2 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (3 * k + 1 + s) 2]
    have h2 : (3 * k + 3 + s) * m = (3 * k + 1 + s) * m + 2 * m := by
      have : 3 * k + 3 + s = (3 * k + 1 + s) + 2 := by omega
      rw [this, Nat.add_mul]
    omega
  have hle_t0 : (3 * k + 1 + s) * (6 * k + 3) + 1 ≤ t0 := by
    have h1 : (3 * k + 1 + s) * (6 * k + 3) + 1 ≤ (3 * k + 3) * (6 * k + 3) + 1 := by
      have := Nat.mul_le_mul_right (6 * k + 3) (by omega : 3 * k + 1 + s ≤ 3 * k + 3)
      omega
    have h2 : (3 * k + 3) * (6 * k + 3) + 1 = (3 * k + 2) * (6 * k + 5) := by
      rw [mul_add_expand, mul_add_expand]
      omega
    omega
  have hq_ge : 3 * k + 3 + s ≤ t0 / m := by
    have h1 : (3 * k + 3 + s) * m ≤ t0 + (6 * k - 1 - 2 * s) := by omega
    have h2' : (t0 / m + 1) * m = t0 + m := by
      rw [Nat.add_mul, Nat.one_mul, ← ht0_eq]
    have h2 : (3 * k + 3 + s) * m < (t0 / m + 1) * m := by omega
    have hlt : 3 * k + 3 + s < t0 / m + 1 := Nat.lt_of_mul_lt_mul_right h2
    omega
  have hr_lt : 6 * k - 1 - 2 * s < m := by omega
  have hdecomp : t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1) =
      (6 * k - 1 - 2 * s) + (t0 / m - (3 * k + 3 + s)) * m := by
    have h1 : (t0 / m - (3 * k + 3 + s)) * m + (3 * k + 3 + s) * m = t0 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge, ← ht0_eq]
    omega
  have hdiv : (t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) / m = t0 / m - (3 * k + 3 + s) := by
    rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
  have hmod : (t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) % m = 6 * k - 1 - 2 * s := by
    rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  change occ3 k ((t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) / m)
                ((t0 - ((3 * k + 1 + s) * (6 * k + 3) + 1)) % m)
  rw [hdiv, hmod]
  have ha_lt_R : 3 * k + 3 + s < R := by
    have h1 : 3 * k + 3 + s < 3 * (3 * k + 1) := by omega
    have h2 : 3 * (3 * k + 1) ≤ m * (3 * k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hqR : (t0 / m - (3 * k + 3 + s)) % R = R - (3 * k + 3 + s) :=
    sub_mod_of_dvd hR hq_ge (by omega) ha_lt_R
  have hR_sub : R - (3 * k + 3 + s) = (3 * k - 1 - s) + (6 * k - 1) * (3 * k + 1) := by
    have h1 : ((6 * k - 1) + 2) * (3 * k + 1) = (6 * k - 1) * (3 * k + 1) + 2 * (3 * k + 1) :=
      Nat.add_mul (6 * k - 1) 2 (3 * k + 1)
    have h2 : (6 * k - 1) + 2 = m := by omega
    rw [h2] at h1
    change R = (6 * k - 1) * (3 * k + 1) + 2 * (3 * k + 1) at h1
    omega
  unfold occ3
  dsimp only
  change (t0 / m - (3 * k + 3 + s)) % R % (3 * k + 1) < 3 * k ∧
    6 * k - 1 - 2 * s = 1 + 2 * ((t0 / m - (3 * k + 3 + s)) % R % (3 * k + 1)) +
      if (t0 / m - (3 * k + 3 + s)) % R / (3 * k + 1) % 2 = 0 ∧
         (t0 / m - (3 * k + 3 + s)) % R / (3 * k + 1) ≤
           2 * ((t0 / m - (3 * k + 3 + s)) % R % (3 * k + 1))
      then 1 else 0
  rw [hqR, hR_sub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hodd_b : ¬ ((6 * k - 1) % 2 = 0 ∧ 6 * k - 1 ≤ 2 * (3 * k - 1 - s)) := by omega
  simp only [hodd_b, ↓reduceIte]
  omega

private theorem step_pred_of_open_left {n v t : Nat} (hv : n ≤ v) (hv1 : 1 ≤ v)
    (ht : selfBanningRow n t = v) (ht1 : 1 ≤ t)
    (hopen : ∀ w : Nat, n ≤ w → w < v → selfBanningRow n (t - 1) ≠ w) :
    selfBanningRow n (t - (v + 1)) = v := by
  have ⟨hge_l, _, hltban_l⟩ := selfBanningRow_spec n (t - 1)
  have ⟨_, hnotban_t, _⟩ := selfBanningRow_spec n t
  have hne_v : selfBanningRow n (t - 1) ≠ v := by
    intro heq
    have hban : IsBanned (selfBanningRow n) t v := ⟨t - 1, by omega, by omega, heq⟩
    rw [← ht] at hban
    exact hnotban_t hban
  have hgt_v : v < selfBanningRow n (t - 1) := by
    rcases Nat.lt_trichotomy (selfBanningRow n (t - 1)) v with hlt | heq | hgt
    · exact False.elim (hopen (selfBanningRow n (t - 1)) hge_l hlt rfl)
    · exact False.elim (hne_v heq)
    · exact hgt
  obtain ⟨s, hslt, hsdist, hsval⟩ := hltban_l v hv hgt_v
  have hs_lt_t : s < t := by omega
  have hnot_dist : ¬ (t ≤ s + v) := by
    intro hdist
    have hban : IsBanned (selfBanningRow n) t v := ⟨s, hs_lt_t, hdist, hsval⟩
    rw [← ht] at hban
    exact hnotban_t hban
  have hs_eq : s = t - (v + 1) := by omega
  rwa [hs_eq] at hsval

/-- Proposition 5.1 (`n ≡ 6 mod 12`): for every odd `k ≥ 1`, any aligned periodic multiple `Q`
of row `6 * k` satisfies `selfBanningRow (6 * k) (Q + 4) ≠ 6 * k + 4`. -/
theorem six_mod_twelve_no_fifth_of_lower (k : Nat) (hk : 1 ≤ k) (hodd : k % 2 = 1)
    (h1 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t)
    (h2 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 1 ↔
      occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (h3 : ∀ t : Nat, selfBanningRow (6 * k) t = 6 * k + 2 ↔
      occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)))
    (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) :
    selfBanningRow (6 * k) (Q + 4) ≠ 6 * k + 4 := by
  intro ha5
  rcases hQ with ⟨L, _, hLQ, hLpos, hLfrom⟩
  let m := 6 * k + 1
  let R := m * (3 * k + 1)
  let P4 := m ^ 2 * (3 * k + 1) * (2 * k + 1)
  let E := 6 * k + 5
  have hprojL : IsEventualPeriod (rowProj (6 * k) 4) L := by
    refine ⟨Q, hLpos, fun t ht => ?_⟩
    unfold rowProj
    rw [hLfrom t ht]
  have hP4_dvd_L : P4 ∣ L := rowProj_four_period_dvd_of_lower k hk h1 h2 h3 hprojL
  have hP4_dvd_Q : P4 ∣ Q := Nat.dvd_trans hP4_dvd_L hLQ
  let t0 := Q + L
  have ht0_a5 : selfBanningRow (6 * k) (t0 + 4) = 6 * k + 4 := by
    have heq : t0 + 4 = (Q + 4) + L := by omega
    rw [heq, hLfrom (Q + 4) (by omega), ha5]
  have hP4_dvd_t0 : P4 ∣ t0 := Nat.dvd_add hP4_dvd_Q hP4_dvd_L
  have hP4_le_t0 : P4 ≤ t0 := by
    have hL_ge : P4 ≤ L := Nat.le_of_dvd hLpos hP4_dvd_L
    omega
  have hchain_le_P4 : (3 * k + 2) * E ≤ P4 := by
    have h1 : 3 * k + 2 ≤ m := by omega
    have h2 : E ≤ m * (2 * k + 1) := by
      have h3m : 3 * m ≤ (2 * k + 1) * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.mul_comm (2 * k + 1) m] at h3m
      omega
    have h3 : (3 * k + 2) * E ≤ m * (m * (2 * k + 1)) := Nat.mul_le_mul h1 h2
    have h4 : m * (m * (2 * k + 1)) * 1 ≤ m * (m * (2 * k + 1)) * (3 * k + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : m * (m * (2 * k + 1)) * (3 * k + 1) = P4 := by
      dsimp only [P4]; rw [Nat.pow_two]; ac_rfl
    omega
  have ht0_ge : (3 * k + 2) * E ≤ t0 := Nat.le_trans hchain_le_P4 hP4_le_t0
  obtain ⟨K, ht0_K⟩ := hP4_dvd_t0
  have hK_pos : 1 ≤ K := by
    cases K with
    | zero =>
      rw [Nat.mul_zero] at ht0_K
      have hpos : 0 < (3 * k + 2) * E := Nat.mul_pos (by omega) (by omega)
      omega
    | succ _ => omega
  have hm_dvd_t0 : m ∣ t0 := by
    refine ⟨K * (R * (2 * k + 1)), ?_⟩
    rw [ht0_K]
    dsimp only [P4, R]
    rw [Nat.pow_two]
    ac_rfl
  let q0 := t0 / m
  have hq0_eq : q0 = K * (R * (2 * k + 1)) := by
    have heq : t0 = (K * (R * (2 * k + 1))) * m := by
      rw [ht0_K]
      dsimp only [P4, R]
      rw [Nat.pow_two]
      ac_rfl
    dsimp only [q0]
    rw [heq, Nat.mul_div_cancel _ (by omega)]
  have ht0_eq : t0 = q0 * m := by
    have hdm := Nat.div_add_mod t0 m
    have h0 : t0 % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd_t0
    rw [h0, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hm_dvd_q0 : m ∣ q0 := by
    rw [hq0_eq]
    refine ⟨K * ((3 * k + 1) * (2 * k + 1)), ?_⟩
    dsimp only [R]; ac_rfl
  have hR_dvd_q0 : R ∣ q0 := by
    rw [hq0_eq]
    refine ⟨K * (2 * k + 1), ?_⟩
    ac_rfl
  have hc1_dvd_q0 : (2 * k + 1) ∣ q0 := by
    rw [hq0_eq]
    refine ⟨K * R, ?_⟩
    ac_rfl
  have hq0_ge_R : R ≤ q0 := by
    rw [hq0_eq]
    have h1 : 1 * (R * 1) ≤ K * (R * (2 * k + 1)) :=
      Nat.mul_le_mul hK_pos (Nat.mul_le_mul_left R (by omega))
    omega
  -- Step 1: `a (t0 - E) = 6 * k + 4`
  have ha_u1 : selfBanningRow (6 * k) (t0 - E) = 6 * k + 4 := by
    have ht0_ge_m3 : m + 3 ≤ t0 := by
      have : 1 * E ≤ (3 * k + 2) * E := Nat.mul_le_mul_right E (by omega)
      omega
    have hq0_ge2 : 2 ≤ q0 := by
      have : 28 ≤ R := Nat.mul_le_mul (by omega : 7 ≤ m) (by omega : 4 ≤ 3 * k + 1)
      omega
    have hdec_m1 : t0 - 1 = (m - 1) + (q0 - 1) * m := by
      have h1 : ((q0 - 1) + 1) * m = (q0 - 1) * m + m := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.sub_add_cancel (by omega), ← ht0_eq] at h1
      omega
    have hdiv_m1 : (t0 - 1) / m = q0 - 1 := by
      rw [hdec_m1, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod_m1 : (t0 - 1) % m = m - 1 := by
      rw [hdec_m1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hm1_open : ∀ w : Nat, 6 * k ≤ w → w < 6 * k + 4 → selfBanningRow (6 * k) (t0 - 1) ≠ w := by
      intro w hw1 hw2 hw_eq
      have hcases : w = 6 * k ∨ w = 6 * k + 1 ∨ w = 6 * k + 2 ∨ w = 6 * k + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have hd := (h1 (t0 - 1)).1 hw_eq
        have h0 := Nat.mod_eq_zero_of_dvd hd
        change (t0 - 1) % m = 0 at h0
        rw [hmod_m1] at h0; omega
      · have ho := (h2 (t0 - 1)).1 hw_eq
        change occ2 k ((t0 - 1) / m) ((t0 - 1) % m) at ho
        rw [hdiv_m1] at ho
        have hlt := ho.1
        change (q0 - 1) % m < 6 * k at hlt
        rw [sub_mod_of_dvd hm_dvd_q0 (by omega) (by omega) (by omega)] at hlt
        omega
      · have ho := (h3 (t0 - 1)).1 hw_eq
        change occ3 k ((t0 - 1) / m) ((t0 - 1) % m) at ho
        rw [hdiv_m1] at ho
        have hlt := ho.1
        have hmodR : (q0 - 1) % R % (3 * k + 1) = (q0 - 1) % (3 * k + 1) :=
          Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left (3 * k + 1) m)
        have hh1_dvd_q0 : (3 * k + 1) ∣ q0 := Nat.dvd_trans (Nat.dvd_mul_left (3 * k + 1) m) hR_dvd_q0
        change (q0 - 1) % R % (3 * k + 1) < 3 * k at hlt
        rw [hmodR, sub_mod_of_dvd hh1_dvd_q0 (by omega) (by omega) (by omega)] at hlt
        omega
      · have hp := (fourth_symbol_iff_of_lower k hk h1 h2 h3 (t0 - 1)).1 hw_eq
        have hlt := hp.1
        change (t0 - 1) / m % (2 * k + 1) < 2 * k at hlt
        rw [hdiv_m1, sub_mod_of_dvd hc1_dvd_q0 (by omega) (by omega) (by omega)] at hlt
        omega
    have hm1_ne5 : selfBanningRow (6 * k) (t0 - 1) ≠ 6 * k + 4 := by
      intro heq
      have ⟨_, hnb, _⟩ := selfBanningRow_spec (6 * k) (t0 + 4)
      rw [ht0_a5] at hnb
      exact hnb ⟨t0 - 1, by omega, by omega, heq⟩
    have ⟨hge_m1, _, hltban_m1⟩ := selfBanningRow_spec (6 * k) (t0 - 1)
    have hgt5 : 6 * k + 4 < selfBanningRow (6 * k) (t0 - 1) := by
      rcases Nat.lt_trichotomy (selfBanningRow (6 * k) (t0 - 1)) (6 * k + 4) with hlt | heq | hgt
      · exact False.elim (hm1_open _ hge_m1 hlt rfl)
      · exact False.elim (hm1_ne5 heq)
      · exact hgt
    obtain ⟨s, hslt, hsdist, hsval⟩ := hltban_m1 (6 * k + 4) (by omega) hgt5
    have ⟨_, hnb_t04, _⟩ := selfBanningRow_spec (6 * k) (t0 + 4)
    rw [ht0_a5] at hnb_t04
    have hnot_ban : ¬ (t0 + 4 ≤ s + (6 * k + 4)) := by
      intro hd
      exact hnb_t04 ⟨s, by omega, hd, hsval⟩
    have hscases : s = t0 - E ∨ s = t0 - m - 3 ∨ s = t0 - m - 2 ∨ s = t0 - m - 1 ∨ s = t0 - m := by
      omega
    rcases hscases with rfl | rfl | rfl | rfl | rfl
    · exact hsval
    · -- `t0 - m - 3` holds Symbol 4
      exfalso
      have hdec : t0 - m - 3 = (m - 3) + (q0 - 2) * m := by
        have h1 : ((q0 - 2) + 2) * m = (q0 - 2) * m + 2 * m := Nat.add_mul (q0 - 2) 2 m
        rw [Nat.sub_add_cancel hq0_ge2, ← ht0_eq] at h1
        omega
      have hdiv : (t0 - m - 3) / m = q0 - 2 := by
        rw [hdec, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (t0 - m - 3) % m = m - 3 := by
        rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hq2_decomp : q0 - 2 = (2 * k - 1) + (K * R - 1) * (2 * k + 1) := by
        have hKR : 1 ≤ K * R := Nat.mul_pos hK_pos (Nat.mul_pos (by omega) (by omega))
        have h1 : ((K * R - 1) + 1) * (2 * k + 1) = (K * R - 1) * (2 * k + 1) + (2 * k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.sub_add_cancel hKR, Nat.mul_assoc, ← hq0_eq] at h1
        omega
      have hq2_div : (q0 - 2) / (2 * k + 1) = K * R - 1 := by
        rw [hq2_decomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hq2_mod : (q0 - 2) % (2 * k + 1) = 2 * k - 1 := by
        rw [hq2_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hoff : schedOff k (K * R - 1) (2 * k - 1) = 1 := by
        have heq : K * R - 1 = (R - 1) + (K - 1) * R := by
          have h1 : ((K - 1) + 1) * R = (K - 1) * R + R := by rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.sub_add_cancel hK_pos] at h1
          have hRpos : 1 ≤ R := Nat.mul_pos (by omega) (by omega)
          omega
        rw [heq, schedOff_add_mul_R k hk (R - 1) (2 * k - 1) (K - 1)]
        exact schedOff_last_group k hk (2 * k - 1)
      have hpos4 : isFourthPos k (t0 - m - 3) := by
        unfold isFourthPos
        dsimp only
        change (t0 - m - 3) / m % (2 * k + 1) < 2 * k ∧
          (t0 - m - 3) % m = 3 * ((t0 - m - 3) / m % (2 * k + 1)) +
            schedOff k ((t0 - m - 3) / m / (2 * k + 1)) ((t0 - m - 3) / m % (2 * k + 1))
        rw [hdiv, hmod, hq2_div, hq2_mod, hoff]
        exact ⟨by omega, by omega⟩
      have ha4 := (fourth_symbol_iff_of_lower k hk h1 h2 h3 (t0 - m - 3)).2 hpos4
      omega
    · -- `t0 - m - 2 = t0 - 1 * (6 * k + 3)` holds Symbol 3
      exfalso
      have heq : t0 - m - 2 = t0 - 1 * (6 * k + 3) := by omega
      rw [heq] at hsval
      have ho3 := occ3_before_multiple_part1 hk hR_dvd_q0 hm_dvd_t0 ht0_ge (Nat.le_refl 1) (by omega)
      have ha3 := (h3 _).2 ho3
      omega
    · -- `t0 - m - 1` holds Symbol 2
      exfalso
      have hdec : t0 - m - 1 = (m - 1) + (q0 - 2) * m := by
        have h1 : ((q0 - 2) + 2) * m = (q0 - 2) * m + 2 * m := Nat.add_mul (q0 - 2) 2 m
        rw [Nat.sub_add_cancel hq0_ge2, ← ht0_eq] at h1
        omega
      have hdiv : (t0 - m - 1) / m = q0 - 2 := by
        rw [hdec, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (t0 - m - 1) % m = m - 1 := by
        rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have ho2 : occ2 k ((t0 - m - 1) / m) ((t0 - m - 1) % m) := by
        rw [hdiv, hmod]
        unfold occ2
        change (q0 - 2) % m < 6 * k ∧ m - 1 = 1 + (q0 - 2) % m
        rw [sub_mod_of_dvd hm_dvd_q0 (by omega) (by omega) (by omega)]
        omega
      have ha2 := (h2 _).2 ho2
      omega
    · -- `t0 - m` holds Symbol 1
      exfalso
      have hd1 : m ∣ t0 - m := Nat.dvd_sub hm_dvd_t0 (Nat.dvd_refl m)
      have ha1 := (h1 _).2 hd1
      omega
  -- Step 2: For every `1 ≤ j ≤ 3 * k + 1`, `t0 - j * E - 1` is free of Symbols 1, 2, 3, 4.
  have hopen_step : ∀ j : Nat, 1 ≤ j → j ≤ 3 * k + 1 →
      ∀ w : Nat, 6 * k ≤ w → w < 6 * k + 4 → selfBanningRow (6 * k) (t0 - j * E - 1) ≠ w := by
    intro j hj1 hjhi w hw1 hw2 hw_eq
    have hcases : w = 6 * k ∨ w = 6 * k + 1 ∨ w = 6 * k + 2 ∨ w = 6 * k + 3 := by omega
    by_cases hj_le_h : j ≤ 3 * k
    · -- Case 1: `1 ≤ j ≤ 3 * k`
      have hne_m : 4 * j + 1 ≠ m := by omega
      have hnot3 : selfBanningRow (6 * k) (t0 - j * E - 1) ≠ 6 * k + 2 := by
        intro ha3
        have ho3 := occ3_before_multiple_part1 hk hR_dvd_q0 hm_dvd_t0 ht0_ge hj1 hj_le_h
        have ha3_y : selfBanningRow (6 * k) (t0 - j * (6 * k + 3)) = 6 * k + 2 := (h3 _).2 ho3
        have ⟨_, hnb_y, _⟩ := selfBanningRow_spec (6 * k) (t0 - j * (6 * k + 3))
        rw [ha3_y] at hnb_y
        have hjE_le : j * E + 1 ≤ t0 := by
          have h1 : j * E ≤ (3 * k) * E := Nat.mul_le_mul_right E hj_le_h
          have h2 : (3 * k) * E + 1 ≤ (3 * k + 2) * E := by
            rw [Nat.add_mul]
            omega
          omega
        have hdiff : j * E + 1 = j * (6 * k + 3) + (2 * j + 1) := by
          have : E = (6 * k + 3) + 2 := by omega
          rw [this, Nat.mul_add]
          omega
        exact hnb_y ⟨t0 - j * E - 1, by omega, by omega, ha3⟩
      by_cases hlt_m : 4 * j + 1 < m
      · -- Subcase 1a: `4 * j + 1 < m`
        have hj_lt2k : j < 2 * k := by omega
        have hq_ge : j + 1 ≤ q0 := by
          have h4 : m ≤ R := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hr_lt : m - (4 * j + 1) < m := by omega
        have hdec : t0 - j * E - 1 = (m - (4 * j + 1)) + (q0 - (j + 1)) * m := by
          have h1 : (q0 - (j + 1)) * m + (j + 1) * m = t0 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge, ← ht0_eq]
          have h2 : j * E = j * m + 4 * j := by
            have : E = m + 4 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm j 4]
          have h3 : (j + 1) * m = j * m + m := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hdiv : (t0 - j * E - 1) / m = q0 - (j + 1) := by
          rw [hdec, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        have hmod : (t0 - j * E - 1) % m = m - (4 * j + 1) := by
          rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rcases hcases with rfl | rfl | rfl | rfl
        · have h0 := Nat.mod_eq_zero_of_dvd ((h1 _).1 hw_eq)
          change (t0 - j * E - 1) % m = 0 at h0
          rw [hmod] at h0; omega
        · have ho := (h2 _).1 hw_eq
          change occ2 k ((t0 - j * E - 1) / m) ((t0 - j * E - 1) % m) at ho
          rw [hdiv, hmod] at ho
          have hr := ho.2
          change m - (4 * j + 1) = 1 + (q0 - (j + 1)) % m at hr
          rw [sub_mod_of_dvd hm_dvd_q0 hq_ge (by omega) (by omega)] at hr
          omega
        · exact hnot3 hw_eq
        · have hp := (fourth_symbol_iff_of_lower k hk h1 h2 h3 _).1 hw_eq
          unfold isFourthPos at hp
          dsimp only at hp
          change (t0 - j * E - 1) / m % (2 * k + 1) < 2 * k ∧
            (t0 - j * E - 1) % m = 3 * ((t0 - j * E - 1) / m % (2 * k + 1)) +
              schedOff k ((t0 - j * E - 1) / m / (2 * k + 1))
                ((t0 - j * E - 1) / m % (2 * k + 1)) at hp
          rw [hdiv, hmod] at hp
          have hqm : (q0 - (j + 1)) % (2 * k + 1) = 2 * k - j := by
            have := sub_mod_of_dvd hc1_dvd_q0 hq_ge (by omega) (by omega : j + 1 < 2 * k + 1)
            omega
          have ⟨hlo, _⟩ := schedOff_bounds k hk ((q0 - (j + 1)) / (2 * k + 1))
            ((q0 - (j + 1)) % (2 * k + 1)) hp.1
          rw [hqm] at hp
          omega
      · -- Subcase 1b: `m < 4 * j + 1 < 2 * m`
        have hgt_m : m < 4 * j + 1 := by omega
        have hlt_2m : 4 * j + 1 < 2 * m := by omega
        have hq_ge : j + 2 ≤ q0 := by
          have h3 : m ≤ R := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hr_lt : 2 * m - (4 * j + 1) < m := by omega
        have hdec : t0 - j * E - 1 = (2 * m - (4 * j + 1)) + (q0 - (j + 2)) * m := by
          have h1 : (q0 - (j + 2)) * m + (j + 2) * m = t0 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge, ← ht0_eq]
          have h2 : j * E = j * m + 4 * j := by
            have : E = m + 4 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm j 4]
          have h3 : (j + 2) * m = j * m + 2 * m := by rw [Nat.add_mul]
          omega
        have hdiv : (t0 - j * E - 1) / m = q0 - (j + 2) := by
          rw [hdec, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
        have hmod : (t0 - j * E - 1) % m = 2 * m - (4 * j + 1) := by
          rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rcases hcases with rfl | rfl | rfl | rfl
        · have h0 := Nat.mod_eq_zero_of_dvd ((h1 _).1 hw_eq)
          change (t0 - j * E - 1) % m = 0 at h0
          rw [hmod] at h0; omega
        · have ho := (h2 _).1 hw_eq
          change occ2 k ((t0 - j * E - 1) / m) ((t0 - j * E - 1) % m) at ho
          rw [hdiv, hmod] at ho
          have hr := ho.2
          change 2 * m - (4 * j + 1) = 1 + (q0 - (j + 2)) % m at hr
          rw [sub_mod_of_dvd hm_dvd_q0 hq_ge (by omega) (by omega)] at hr
          omega
        · exact hnot3 hw_eq
        · have hp := (fourth_symbol_iff_of_lower k hk h1 h2 h3 _).1 hw_eq
          unfold isFourthPos at hp
          dsimp only at hp
          change (t0 - j * E - 1) / m % (2 * k + 1) < 2 * k ∧
            (t0 - j * E - 1) % m = 3 * ((t0 - j * E - 1) / m % (2 * k + 1)) +
              schedOff k ((t0 - j * E - 1) / m / (2 * k + 1))
                ((t0 - j * E - 1) / m % (2 * k + 1)) at hp
          rw [hdiv, hmod] at hp
          have ⟨hlo, hhi⟩ := schedOff_bounds k hk ((q0 - (j + 2)) / (2 * k + 1))
            ((q0 - (j + 2)) % (2 * k + 1)) hp.1
          by_cases hc1 : j + 2 < 2 * k + 1
          · have hqm : (q0 - (j + 2)) % (2 * k + 1) = 2 * k - 1 - j := by
              have := sub_mod_of_dvd hc1_dvd_q0 hq_ge (by omega) hc1
              omega
            rw [hqm] at hp hlo hhi
            omega
          · by_cases hc2 : j + 2 = 2 * k + 1
            · have hqm : (q0 - (j + 2)) % (2 * k + 1) = 0 :=
                sub_mod_of_dvd_zero hc1_dvd_q0 (hc2 ▸ Nat.dvd_refl _)
              rw [hqm] at hp hlo hhi
              omega
            · have hqm : (q0 - (j + 2)) % (2 * k + 1) = 4 * k - j := by
                have := sub_mod_of_dvd_two hc1_dvd_q0 hq_ge (by omega) (by omega)
                omega
              rw [hqm] at hp hlo hhi
              omega
    · -- Case 2: `j = 3 * k + 1`
      have hj_eq : j = 3 * k + 1 := by omega
      subst hj_eq
      have hq_ge : 3 * k + 4 ≤ q0 := by
        have h2 : m ≤ R := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hr_lt : m - 3 < m := by omega
      have hdec : t0 - (3 * k + 1) * E - 1 = (m - 3) + (q0 - (3 * k + 4)) * m := by
        have h1 : (q0 - (3 * k + 4)) * m + (3 * k + 4) * m = t0 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_ge, ← ht0_eq]
        have h2 : (3 * k + 1) * E = (3 * k + 1) * m + 4 * (3 * k + 1) := by
          have : E = m + 4 := by omega
          rw [this, Nat.mul_add, Nat.mul_comm (3 * k + 1) 4]
        have h3 : (3 * k + 4) * m = (3 * k + 1) * m + 3 * m := by
          have : 3 * k + 4 = (3 * k + 1) + 3 := by omega
          rw [this, Nat.add_mul]
        omega
      have hdiv : (t0 - (3 * k + 1) * E - 1) / m = q0 - (3 * k + 4) := by
        rw [hdec, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hmod : (t0 - (3 * k + 1) * E - 1) % m = m - 3 := by
        rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      rcases hcases with rfl | rfl | rfl | rfl
      · have h0 := Nat.mod_eq_zero_of_dvd ((h1 _).1 hw_eq)
        change (t0 - (3 * k + 1) * E - 1) % m = 0 at h0
        rw [hmod] at h0; omega
      · have ho := (h2 _).1 hw_eq
        change occ2 k ((t0 - (3 * k + 1) * E - 1) / m) ((t0 - (3 * k + 1) * E - 1) % m) at ho
        rw [hdiv, hmod] at ho
        have hr := ho.2
        change m - 3 = 1 + (q0 - (3 * k + 4)) % m at hr
        by_cases hk1 : k = 1
        · subst hk1
          have hqm : (q0 - 7) % 7 = 0 := sub_mod_of_dvd_zero hm_dvd_q0 (Nat.dvd_refl 7)
          rw [hqm] at hr
          omega
        · have hqm : (q0 - (3 * k + 4)) % m = m - (3 * k + 4) :=
            sub_mod_of_dvd hm_dvd_q0 hq_ge (by omega) (by omega)
          rw [hqm] at hr
          omega
      · have ho3 := occ3_before_multiple_part2 hk hR_dvd_q0 hm_dvd_t0 ht0_ge (by omega : 1 ≤ 2)
        have ha3_prev : selfBanningRow (6 * k) (t0 - ((3 * k + 1 + 1) * (6 * k + 3) + 1)) = 6 * k + 2 :=
          (h3 _).2 ho3
        have hprev_eq : (3 * k + 1 + 1) * (6 * k + 3) + 1 = (3 * k + 1) * E + 2 := by
          dsimp only [E]
          have : 3 * k + 1 + 1 = 3 * k + 2 := by omega
          rw [this, mul_add_expand, mul_add_expand]
          omega
        rw [hprev_eq] at ha3_prev
        have ⟨_, hnb, _⟩ := selfBanningRow_spec (6 * k) (t0 - (3 * k + 1) * E - 1)
        rw [hw_eq] at hnb
        have hle_prev : (3 * k + 1) * E + 2 ≤ t0 := by
          have h1 : (3 * k + 2) * E = (3 * k + 1) * E + E := by
            have : 3 * k + 2 = (3 * k + 1) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        exact hnb ⟨t0 - ((3 * k + 1) * E + 2), by omega, by omega, ha3_prev⟩
      · have hp := (fourth_symbol_iff_of_lower k hk h1 h2 h3 _).1 hw_eq
        unfold isFourthPos at hp
        dsimp only at hp
        change (t0 - (3 * k + 1) * E - 1) / m % (2 * k + 1) < 2 * k ∧
          (t0 - (3 * k + 1) * E - 1) % m = 3 * ((t0 - (3 * k + 1) * E - 1) / m % (2 * k + 1)) +
            schedOff k ((t0 - (3 * k + 1) * E - 1) / m / (2 * k + 1))
              ((t0 - (3 * k + 1) * E - 1) / m % (2 * k + 1)) at hp
        rw [hdiv, hmod] at hp
        have ⟨hlo, hhi⟩ := schedOff_bounds k hk ((q0 - (3 * k + 4)) / (2 * k + 1))
          ((q0 - (3 * k + 4)) % (2 * k + 1)) hp.1
        by_cases hk1 : k = 1
        · subst hk1
          have hq7 : (q0 - 7) % 3 = 2 := by
            rcases hc1_dvd_q0 with ⟨c, hqc⟩
            have hc3 : 3 ≤ c := by omega
            have h3c : 3 * c = 9 + (c - 3) * 3 := by
              have h1 : 3 * ((c - 3) + 3) = 3 * (c - 3) + 3 * 3 := Nat.mul_add 3 (c - 3) 3
              rw [Nat.sub_add_cancel hc3] at h1
              rw [h1, Nat.mul_comm 3 (c - 3), Nat.add_comm]
            have heq : q0 - 7 = 2 + (c - 3) * 3 := by omega
            rw [heq, Nat.add_mul_mod_self_right]
          rw [hq7] at hp
          omega
        · have hk3 : 3 ≤ k := by omega
          have hqm : (q0 - (3 * k + 4)) % (2 * k + 1) = k - 2 := by
            have := sub_mod_of_dvd_two hc1_dvd_q0 hq_ge (by omega) (by omega)
            omega
          rw [hqm] at hp hlo hhi
          omega
  -- Step 3: Induct backward from `j = 1` to `j = 3 * k + 2`: `a (t0 - j * E) = 6 * k + 4`
  have hchain : ∀ j : Nat, 1 ≤ j → j ≤ 3 * k + 2 →
      selfBanningRow (6 * k) (t0 - j * E) = 6 * k + 4 := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hjhi
      cases j with
      | zero => simpa using ha_u1
      | succ j' =>
        have hprev := ih (by omega) (by omega)
        have hge_sub : (j' + 1) * E + 1 ≤ t0 := by
          have h1 : (j' + 2) * E = (j' + 1) * E + E := by
            have : j' + 2 = (j' + 1) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          have h2 : (j' + 2) * E ≤ (3 * k + 2) * E := Nat.mul_le_mul_right E hjhi
          omega
        have hstep := step_pred_of_open_left (n := 6 * k) (v := 6 * k + 4) (t := t0 - (j' + 1) * E)
          (by omega) (by omega) hprev (by omega) (hopen_step (j' + 1) (by omega) (by omega))
        have hidx : t0 - (j' + 1) * E - (6 * k + 4 + 1) = t0 - (j' + 1 + 1) * E := by
          have : (j' + 1 + 1) * E = (j' + 1) * E + (6 * k + 4 + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rwa [hidx] at hstep
  -- Step 4: Contradiction at `j = 3 * k + 2`: `t0 - (3 * k + 2) * E` holds Symbol 3!
  have ha5_end := hchain (3 * k + 2) (by omega) (Nat.le_refl _)
  have ho3_end := occ3_before_multiple_part2 hk hR_dvd_q0 hm_dvd_t0 ht0_ge (Nat.le_refl 2)
  have hend_eq : (3 * k + 1 + 2) * (6 * k + 3) + 1 = (3 * k + 2) * E := by
    dsimp only [E]
    have : 3 * k + 1 + 2 = 3 * k + 3 := by omega
    rw [this, mul_add_expand, mul_add_expand]
    omega
  rw [hend_eq] at ho3_end
  have ha3_end : selfBanningRow (6 * k) (t0 - (3 * k + 2) * E) = 6 * k + 2 := (h3 _).2 ho3_end
  omega

end SelfBanningRowsOpeningRunDeparture
