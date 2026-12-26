/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs
public import SelfBanningRowsOpeningRunDeparture.Periodicity
public import SelfBanningRowsOpeningRunDeparture.SmallResidues
public import SelfBanningRowsOpeningRunDeparture.CorridorBridge
public import SelfBanningRowsOpeningRunDeparture.TwelveKTables
public import SelfBanningRowsOpeningRunDeparture.FiniteCases

/-!
# Self-Banning Rows (OEIS A398589): Opening-Run Departure Index (`Basic`)

Assembles the complete, unconditional, pure-kernel proof of the opening-run departure theorem
for every row `n ≥ 3` of OEIS A398589:
- `twelve_k_no_fifth_at_aligned`: for every `k ≥ 3` (`n = 12 * k ≥ 36`), `a_{12k}(Q + 4) ≠ 12k + 4`.
- `departure_index_exact`: for every `n ≥ 3`, `HasDepartureIndex n (expectedDeparture n)`.
- `departure_eq_min_leastNonDivisor`: for every `n ≥ 3` with `n ≠ 12`,
  `HasDepartureIndex n (min (leastNonDivisor n) 4)`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-- Fifth-symbol extinction for all `n = 12 * k` with `k ≥ 3` (`n ≥ 36`): for every aligned
periodic multiple `Q`, `a_{12k}(Q + 4) ≠ 12k + 4`. -/
theorem twelve_k_no_fifth_at_aligned (k : Nat) (hk : 3 ≤ k) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (12 * k)) Q) :
    selfBanningRow (12 * k) (Q + 4) ≠ 12 * k + 4 := by
  by_cases h6 : 6 ≤ k
  · exact twelve_k_no_fifth_of_cf_merge k hk (twelve_k_merge_ge6 k h6) Q hQ
  · exact twelve_k_no_fifth_of_cf_merge k hk (twelve_k_merge_345 k (by omega)) Q hQ

/-- Main Theorem: exact opening-run departure index for every row `n ≥ 3` of OEIS A398589.
For every aligned periodic multiple `Q` of `selfBanningRow n`, the periodic part replays the
opening run `n, n+1, ...` for exactly `2` terms when `n` is odd, `3` terms when `n` is even
with `3 ∤ n`, `4` terms when `6 ∣ n` and `n ≠ 12`, and `5` terms for the unique sporadic
exception `n = 12`. -/
theorem departure_index_exact (n : Nat) (hn : 3 ≤ n) :
    HasDepartureIndex n (expectedDeparture n) := by
  refine ⟨exists_aligned_multiple n (by omega), fun Q hQ => ?_⟩
  unfold expectedDeparture
  by_cases h12 : n = 12
  · subst h12
    simp only [↓reduceIte]
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hi4 : i < 4
      · rw [alignedMultiple_opening_four 2 (by omega) Q hQ i hi4, opening_run 12 i (by omega)]
      · have hi_eq : i = 4 := by omega
        subst hi_eq
        rw [twelve_fifth_at_aligned Q hQ, opening_run 12 4 (by omega)]
    · rw [opening_run 12 5 (by omega)]
      exact twelve_no_sixth_at_aligned Q hQ
  · simp only [h12, ↓reduceIte]
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      refine ⟨fun i hi => ?_, ?_⟩
      · exact aligned_eq_of_pure_proj_lt (n := n) (K := 2) (P := (n + 1) ^ 2)
          (Nat.pow_pos (by omega : 0 < n + 1))
          (rowProj_two_periodic n (by omega)) hQ
          (by rw [opening_run n i (by omega)]; omega)
      · rw [opening_run n 2 (by omega)]
        exact odd_no_third_at_aligned n hn hodd Q hQ
    · simp only [hodd, ↓reduceIte]
      have heven : n % 2 = 0 := by omega
      by_cases hndiv3 : n % 3 ≠ 0
      · have hif : (if n % 3 ≠ 0 then 3 else 4) = 3 := by split <;> first | rfl | contradiction
        rw [hif]
        have hn4 : 4 ≤ n := by omega
        let h := n / 2
        have hn2h : n = 2 * h := by omega
        refine ⟨fun i hi => ?_, ?_⟩
        · have hopen : selfBanningRow n i < n + 3 := by
            rw [opening_run n i (by omega)]; omega
          have hper3 : ∀ s : Nat, rowProj n 3 (s + (2 * h + 1) ^ 2 * (h + 1)) = rowProj n 3 s := by
            intro s; rw [hn2h]; exact rowProj_three_periodic h (by omega) s
          exact aligned_eq_of_pure_proj_lt (n := n) (K := 3) (P := (2 * h + 1) ^ 2 * (h + 1))
            (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2 * h + 1)) (by omega : 0 < h + 1))
            hper3 hQ hopen
        · rw [opening_run n 3 (by omega)]
          exact even_not_div3_no_fourth_at_aligned n hn4 heven hndiv3 Q hQ
      · have hif : (if n % 3 ≠ 0 then 3 else 4) = 4 := by split <;> first | contradiction | rfl
        rw [hif]
        have hdiv3 : n % 3 = 0 := by omega
        let m := n / 6
        have hn6m : n = 6 * m := by omega
        have hm1 : 1 ≤ m := by omega
        refine ⟨fun i hi => ?_, ?_⟩
        · rw [hn6m] at hQ ⊢
          rw [alignedMultiple_opening_four m hm1 Q hQ i hi, opening_run (6 * m) i (by omega)]
        · rw [opening_run n 4 (by omega)]
          by_cases hmodd : m % 2 = 1
          · rw [hn6m] at hQ ⊢
            exact six_mod_twelve_no_fifth m hm1 hmodd Q hQ
          · let k := m / 2
            have hn12k : n = 12 * k := by omega
            by_cases hk2 : k = 2
            · have hn24 : n = 24 := by omega
              subst hn24
              exact twentyfour_no_fifth_at_aligned Q hQ
            · have hk3 : 3 ≤ k := by omega
              rw [hn12k] at hQ ⊢
              exact twelve_k_no_fifth_at_aligned k hk3 Q hQ

/-- Clipped least-nondivisor characterization: for every `n ≥ 3` with `n ≠ 12`, the opening-run
departure index of row `n` equals `min (leastNonDivisor n) 4`. -/
theorem departure_eq_min_leastNonDivisor (n : Nat) (hn : 3 ≤ n) (h12 : n ≠ 12) :
    HasDepartureIndex n (min (leastNonDivisor n) 4) := by
  rw [← expectedDeparture_eq_min_leastNonDivisor n hn h12]
  exact departure_index_exact n hn

end SelfBanningRowsOpeningRunDeparture
