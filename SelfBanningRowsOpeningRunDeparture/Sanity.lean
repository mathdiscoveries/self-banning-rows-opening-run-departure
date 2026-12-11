/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs
public import SelfBanningRowsOpeningRunDeparture.Basic

/-!
# Sanity & Hypothesis-Satisfiability Checks (`Sanity`) for `Challenge`

Concrete pure-kernel positive, negative, and hypothesis-satisfiability checks verifying that every
specification predicate and helper in `Challenge.lean` (`Defs.lean`) agrees with OEIS A398589
and has satisfiable hypotheses, with zero `sorry`, zero `axiom`, zero `native_decide`, and
zero Mathlib dependencies.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture.Sanity

/-! ### 1. Concrete OEIS A398589 row prefix and banning checks -/

/-- Row `n = 1` (OEIS A364447): `[1, 2, 1, 3, 1, 2, 1, 3]`. -/
theorem row1_prefix :
    [selfBanningRow 1 0, selfBanningRow 1 1, selfBanningRow 1 2, selfBanningRow 1 3,
     selfBanningRow 1 4, selfBanningRow 1 5, selfBanningRow 1 6, selfBanningRow 1 7] =
    [1, 2, 1, 3, 1, 2, 1, 3] :=
  rfl

/-- Row `n = 2` (OEIS A399708): `[2, 3, 4, 2, 5, 3, 2, 4, 6, 2, 3, 5]`. -/
theorem row2_prefix :
    [selfBanningRow 2 0, selfBanningRow 2 1, selfBanningRow 2 2, selfBanningRow 2 3,
     selfBanningRow 2 4, selfBanningRow 2 5, selfBanningRow 2 6, selfBanningRow 2 7,
     selfBanningRow 2 8, selfBanningRow 2 9, selfBanningRow 2 10, selfBanningRow 2 11] =
    [2, 3, 4, 2, 5, 3, 2, 4, 6, 2, 3, 5] :=
  rfl

/-- Row `n = 3`: `[3, 4, 5, 6, 3, 7, 4, 8, 3, 5, 6, 4]`. -/
theorem row3_prefix :
    [selfBanningRow 3 0, selfBanningRow 3 1, selfBanningRow 3 2, selfBanningRow 3 3,
     selfBanningRow 3 4, selfBanningRow 3 5, selfBanningRow 3 6, selfBanningRow 3 7,
     selfBanningRow 3 8, selfBanningRow 3 9, selfBanningRow 3 10, selfBanningRow 3 11] =
    [3, 4, 5, 6, 3, 7, 4, 8, 3, 5, 6, 4] :=
  rfl

/-- Row `n = 4`: `[4, 5, 6, 7, 8, 4, 9, 5, 10, 6, 4, 7]`. -/
theorem row4_prefix :
    [selfBanningRow 4 0, selfBanningRow 4 1, selfBanningRow 4 2, selfBanningRow 4 3,
     selfBanningRow 4 4, selfBanningRow 4 5, selfBanningRow 4 6, selfBanningRow 4 7,
     selfBanningRow 4 8, selfBanningRow 4 9, selfBanningRow 4 10, selfBanningRow 4 11] =
    [4, 5, 6, 7, 8, 4, 9, 5, 10, 6, 4, 7] :=
  rfl

/-- At `t = 3` in row `3`, value `3` IS banned (because `a 0 = 3` and `3 ≤ 0 + 3`). -/
theorem row3_t3_three_banned : IsBanned (selfBanningRow 3) 3 3 :=
  ⟨0, by decide, by decide, rfl⟩

/-- At `t = 4`, value `3` is NOT banned (since `a 0 = 3` has `4 > 0 + 3` and `a 1, a 2, a 3 ∈ {4,5,6}`). -/
theorem row3_t4_three_not_banned : ¬ IsBanned (selfBanningRow 3) 4 3 := by
  rintro ⟨s, hst, hdist, hval⟩
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs with rfl | rfl | rfl <;> exact absurd hval (by decide)

/-- At `t = 7`, value `5` IS banned (`a 2 = 5` and `7 ≤ 2 + 5`), forcing `a 7 = 8 ≠ 5`. -/
theorem row3_t7_five_banned : IsBanned (selfBanningRow 3) 7 5 ∧ selfBanningRow 3 7 = 8 :=
  ⟨⟨2, by decide, by decide, rfl⟩, rfl⟩

/-- At `t = 9`, value `5` is NOT banned (`a 2 = 5` is at distance `7 > 5`). -/
theorem row3_t9_five_not_banned : ¬ IsBanned (selfBanningRow 3) 9 5 := by
  rintro ⟨s, hst, hdist, hval⟩
  have hs : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact absurd hval (by decide)

/-- Value and separation checks for `expectedDeparture` and `leastNonDivisor`. -/
theorem expectedDeparture_samples :
    expectedDeparture 3 = 2 ∧
    expectedDeparture 4 = 3 ∧
    expectedDeparture 6 = 4 ∧
    expectedDeparture 12 = 5 ∧
    expectedDeparture 24 = 4 := by
  decide

/-- Separation from OEIS A007978 (`leastNonDivisor`) at `n = 24`: `m(24) = 5`, `s₀(24) = 4`. -/
theorem leastNonDivisor_24_sep :
    leastNonDivisor 24 = 5 ∧ expectedDeparture 24 = 4 := by
  decide

/-- Negative control: `row 3` is NOT periodic of period `4` (`a 3 = 6 ≠ 8 = a 7`). -/
theorem row3_not_period_4 : selfBanningRow 3 (3 + 4) ≠ selfBanningRow 3 3 := by
  decide

/-! ### 2. Affirmative and negative tests for every `Spec` definition -/

theorem selfBanningRevPrefix_pos : selfBanningRevPrefix 3 2 = [4, 3] := rfl
theorem selfBanningRevPrefix_neg : selfBanningRevPrefix 3 2 ≠ [3, 4] := by decide

theorem firstUnbannedRev_pos : firstUnbannedRev [1] 1 1 = 2 := rfl
theorem firstUnbannedRev_neg : firstUnbannedRev [1] 1 1 ≠ 1 := by decide

theorem isBannedRev_pos : isBannedRev [1] 1 1 = true := rfl
theorem isBannedRev_neg : isBannedRev [1] 1 1 ≠ false := by decide

theorem isSelfBanningRow_pos : IsSelfBanningRow 1 (selfBanningRow 1) := selfBanningRow_spec 1
theorem isSelfBanningRow_neg : ¬ IsSelfBanningRow 1 (fun _ => 0) := fun h => by
  have h0 := (h 0).1; dsimp only at h0; omega

theorem hasDepartureIndex_pos : HasDepartureIndex 3 2 := departure_index_exact 3 (by decide)
theorem hasDepartureIndex_neg : ¬ HasDepartureIndex 3 3 := fun h => by
  have hne := hasDepartureIndex_unique (departure_index_exact 3 (by decide)) h
  simp [expectedDeparture] at hne

theorem isAlignedMultiple_pos : IsAlignedMultiple (selfBanningRow 1) 4 :=
  ⟨4, row_one_purely_periodic.2, Nat.dvd_refl 4,
    ⟨by decide, fun t _ => row_one_purely_periodic.1.2 t (Nat.zero_le t)⟩⟩

theorem isAlignedMultiple_neg : ¬ IsAlignedMultiple (selfBanningRow 1) 1 := by
  rintro ⟨L, _, hLdvd, hLfrom⟩
  have h4le : 4 ≤ L := row_one_purely_periodic.2.2 L ⟨1, hLfrom⟩
  have hLle1 : L ≤ 1 := Nat.le_of_dvd (by decide) hLdvd
  omega

theorem isEventualPeriodFrom_pos : IsEventualPeriodFrom (selfBanningRow 1) 4 0 :=
  row_one_purely_periodic.1

theorem isEventualPeriodFrom_neg : ¬ IsEventualPeriodFrom (selfBanningRow 1) 2 0 := by
  rintro ⟨_, hper⟩
  exact absurd (hper 1 (Nat.zero_le 1)) (by decide)

theorem isLeastEventualPeriod_pos : IsLeastEventualPeriod (selfBanningRow 1) 4 :=
  row_one_purely_periodic.2

theorem isLeastEventualPeriod_neg : ¬ IsLeastEventualPeriod (selfBanningRow 1) 2 := by
  rintro ⟨h2, _⟩
  have h4le : 4 ≤ 2 := row_one_purely_periodic.2.2 2 h2
  omega

theorem isEventualPeriod_pos : IsEventualPeriod (selfBanningRow 1) 4 :=
  ⟨0, row_one_purely_periodic.1⟩

theorem isEventualPeriod_neg : ¬ IsEventualPeriod (fun t => t) 1 := by
  rintro ⟨T, _, hper⟩
  have hT := hper T (Nat.le_refl T)
  dsimp only at hT
  omega

theorem leastNonDivisorAux_pos : leastNonDivisorAux 6 1 7 = 4 := rfl
theorem leastNonDivisorAux_neg : leastNonDivisorAux 6 1 7 ≠ 3 := by decide
theorem leastNonDivisor_neg : leastNonDivisor 24 ≠ 4 := by decide
theorem expectedDeparture_neg : expectedDeparture 12 ≠ 4 := by decide

theorem rowProj_pos : rowProj 3 2 0 = 3 := rfl
theorem rowProj_neg : rowProj 3 2 2 ≠ 5 := by decide

/-! ### 3. Kernel-bound hypothesis-satisfiability checks for every `Spec` theorem -/

theorem exists_not_mem_range_aux_nonvacuous :
    ∃ (k : Nat), ∃ (l : List Nat), ∃ (_v : Nat), ∃ (_ : l.length ≤ k), True :=
  ⟨0, [], 0, Nat.le_refl 0, trivial⟩

theorem expectedDeparture_eq_min_leastNonDivisor_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 3 ≤ n), ∃ (_ : n ≠ 12), True :=
  ⟨3, Nat.le_refl 3, by decide, trivial⟩

theorem firstUnbannedRev_ge_nonvacuous :
    ∃ (_l : List Nat), ∃ (_v : Nat), ∃ (_fuel : Nat), True :=
  ⟨[], 1, 0, trivial⟩

theorem firstUnbannedRev_lt_banned_nonvacuous :
    ∃ (l : List Nat), ∃ (v : Nat), ∃ (fuel : Nat), ∃ (w : Nat),
      ∃ (_ : v ≤ w), ∃ (_ : w < firstUnbannedRev l v fuel), True :=
  ⟨[1], 1, 1, 1, Nat.le_refl 1, by decide, trivial⟩

theorem firstUnbannedRev_not_banned_of_exists_nonvacuous :
    ∃ (l : List Nat), ∃ (v : Nat), ∃ (fuel : Nat),
      ∃ (_ : ∃ (w : Nat), v ≤ w ∧ w ≤ v + fuel ∧ isBannedRev l w w = false), True :=
  ⟨[], 1, 0, ⟨1, Nat.le_refl 1, Nat.le_refl 1, rfl⟩, trivial⟩

theorem hasDepartureIndex_unique_nonvacuous :
    ∃ (n : Nat), ∃ (s₁ : Nat), ∃ (s₂ : Nat),
      ∃ (_ : HasDepartureIndex n s₁), ∃ (_ : HasDepartureIndex n s₂), True :=
  ⟨3, 2, 2, departure_index_exact 3 (by decide), departure_index_exact 3 (by decide), trivial⟩

theorem isBannedRev_eq_true_iff_nonvacuous :
    ∃ (_l : List Nat), ∃ (_v : Nat), ∃ (_rem : Nat), True :=
  ⟨[], 1, 0, trivial⟩

theorem isBannedRev_prefix_iff_nonvacuous :
    ∃ (_n : Nat), ∃ (_t : Nat), ∃ (_v : Nat), True :=
  ⟨1, 0, 1, trivial⟩

theorem isSelfBanningRow_unique_nonvacuous :
    ∃ (n : Nat), ∃ (a : Nat → Nat), ∃ (b : Nat → Nat),
      ∃ (_ : IsSelfBanningRow n a), ∃ (_ : IsSelfBanningRow n b), True :=
  ⟨1, selfBanningRow 1, selfBanningRow 1, selfBanningRow_spec 1, selfBanningRow_spec 1, trivial⟩

theorem leastNonDivisorAux_ge_nonvacuous :
    ∃ (_n : Nat), ∃ (_d : Nat), ∃ (_f : Nat), True :=
  ⟨1, 1, 1, trivial⟩

theorem mem_of_isBannedRev_eq_true_nonvacuous :
    ∃ (l : List Nat), ∃ (v : Nat), ∃ (rem : Nat), ∃ (_ : isBannedRev l v rem = true), True :=
  ⟨[1], 1, 1, rfl, trivial⟩

theorem selfBanningRevPrefix_getElem_nonvacuous :
    ∃ (n : Nat), ∃ (t : Nat), ∃ (j : Nat), ∃ (s : Nat),
      ∃ (_ : j < (selfBanningRevPrefix n t).length), ∃ (_ : s + j + 1 = t), True :=
  ⟨1, 1, 0, 0, by decide, rfl, trivial⟩

theorem selfBanningRevPrefix_length_nonvacuous :
    ∃ (_n : Nat), ∃ (_t : Nat), True :=
  ⟨1, 0, trivial⟩

theorem selfBanningRow_spec_nonvacuous :
    ∃ (_n : Nat), ∃ (_t : Nat), True :=
  ⟨1, 0, trivial⟩

/-! ### 4. Kernel-bound hypothesis-satisfiability checks for `Challenge.lean` compared theorems -/

theorem departure_index_exact_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 3 ≤ n), True :=
  ⟨3, Nat.le_refl 3, trivial⟩

theorem departure_eq_min_leastNonDivisor_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 3 ≤ n), ∃ (_ : n ≠ 12), True :=
  ⟨3, Nat.le_refl 3, by decide, trivial⟩

theorem opening_run_nonvacuous :
    ∃ (n : Nat), ∃ (s : Nat), ∃ (_ : s ≤ n), True :=
  ⟨3, 0, Nat.zero_le 3, trivial⟩

theorem row_upper_bound_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), ∃ (_t : Nat), True :=
  ⟨1, Nat.le_refl 1, 0, trivial⟩

theorem eventually_periodic_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem leastEventualPeriod_dvd_nonvacuous :
    ∃ (a : Nat → Nat), ∃ (L : Nat), ∃ (P : Nat),
      ∃ (_ : IsLeastEventualPeriod a L), ∃ (_ : IsEventualPeriod a P), True :=
  ⟨selfBanningRow 1, 4, 4, row_one_purely_periodic.2, ⟨0, row_one_purely_periodic.1⟩, trivial⟩

theorem leastEventualPeriod_unique_nonvacuous :
    ∃ (a : Nat → Nat), ∃ (L₁ : Nat), ∃ (L₂ : Nat),
      ∃ (_ : IsLeastEventualPeriod a L₁), ∃ (_ : IsLeastEventualPeriod a L₂), True :=
  ⟨selfBanningRow 1, 4, 4, row_one_purely_periodic.2, row_one_purely_periodic.2, trivial⟩

theorem exists_aligned_multiple_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem alignedMultiple_eq_nonvacuous :
    ∃ (a : Nat → Nat), ∃ (Q₁ : Nat), ∃ (Q₂ : Nat),
      ∃ (_ : IsAlignedMultiple a Q₁), ∃ (_ : IsAlignedMultiple a Q₂), ∃ (_s : Nat), True :=
  ⟨selfBanningRow 1, 4, 4, isAlignedMultiple_pos, isAlignedMultiple_pos, 0, trivial⟩

theorem first_symbol_iff_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), ∃ (_t : Nat), True :=
  ⟨1, Nat.le_refl 1, 0, trivial⟩

theorem rowProj_two_periodic_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), ∃ (_t : Nat), True :=
  ⟨1, Nat.le_refl 1, 0, trivial⟩

theorem rowProj_two_least_period_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 1 ≤ n), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem rowProj_three_periodic_nonvacuous :
    ∃ (h : Nat), ∃ (_ : 1 ≤ h), ∃ (_t : Nat), True :=
  ⟨1, Nat.le_refl 1, 0, trivial⟩

theorem rowProj_three_least_period_nonvacuous :
    ∃ (h : Nat), ∃ (_ : 1 ≤ h), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem rowProj_four_periodic_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 1 ≤ k), ∃ (_t : Nat), True :=
  ⟨1, Nat.le_refl 1, 0, trivial⟩

theorem rowProj_four_least_period_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 1 ≤ k), True :=
  ⟨1, Nat.le_refl 1, trivial⟩

theorem odd_no_third_at_aligned_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 3 ≤ n), ∃ (_ : n % 2 = 1), ∃ (Q : Nat),
      ∃ (_ : IsAlignedMultiple (selfBanningRow n) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 3 (by decide)
  exact ⟨3, Nat.le_refl 3, rfl, Q, hQ, trivial⟩

theorem even_not_div3_no_fourth_at_aligned_nonvacuous :
    ∃ (n : Nat), ∃ (_ : 4 ≤ n), ∃ (_ : n % 2 = 0), ∃ (_ : n % 3 ≠ 0), ∃ (Q : Nat),
      ∃ (_ : IsAlignedMultiple (selfBanningRow n) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 4 (by decide)
  exact ⟨4, Nat.le_refl 4, rfl, by decide, Q, hQ, trivial⟩

theorem alignedMultiple_opening_four_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 1 ≤ k), ∃ (Q : Nat),
      ∃ (_ : IsAlignedMultiple (selfBanningRow (6 * k)) Q), ∃ (s : Nat), ∃ (_ : s < 4), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 6 (by decide)
  exact ⟨1, Nat.le_refl 1, Q, hQ, 0, by decide, trivial⟩

theorem six_mod_twelve_no_fifth_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 1 ≤ k), ∃ (_ : k % 2 = 1), ∃ (Q : Nat),
      ∃ (_ : IsAlignedMultiple (selfBanningRow (6 * k)) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 6 (by decide)
  exact ⟨1, Nat.le_refl 1, rfl, Q, hQ, trivial⟩

theorem twelve_k_no_fifth_at_aligned_nonvacuous :
    ∃ (k : Nat), ∃ (_ : 3 ≤ k), ∃ (Q : Nat),
      ∃ (_ : IsAlignedMultiple (selfBanningRow (12 * k)) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 36 (by decide)
  exact ⟨3, Nat.le_refl 3, Q, hQ, trivial⟩

theorem twentyfour_no_fifth_at_aligned_nonvacuous :
    ∃ (Q : Nat), ∃ (_ : IsAlignedMultiple (selfBanningRow 24) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 24 (by decide)
  exact ⟨Q, hQ, trivial⟩

theorem twelve_fifth_at_aligned_nonvacuous :
    ∃ (Q : Nat), ∃ (_ : IsAlignedMultiple (selfBanningRow 12) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 12 (by decide)
  exact ⟨Q, hQ, trivial⟩

theorem twelve_no_sixth_at_aligned_nonvacuous :
    ∃ (Q : Nat), ∃ (_ : IsAlignedMultiple (selfBanningRow 12) Q), True := by
  obtain ⟨Q, hQ⟩ := exists_aligned_multiple 12 (by decide)
  exact ⟨Q, hQ, trivial⟩

end SelfBanningRowsOpeningRunDeparture.Sanity
