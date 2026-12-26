/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.TwelveKEven
public import SelfBanningRowsOpeningRunDeparture.TwelveKOdd

/-!
# Master `12k` Backward-Chain Merger for All `k ≥ 6` (`TwelveKTables`)

Combines the pure-kernel verified even-`k` (`TwelveKEven`) and odd-`k` (`TwelveKOdd`)
regime certificates via `merge_of_chain_and_terminal` into `twelve_k_merge_ge6`.
Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-- Master backward-chain merger theorem for ALL `k ≥ 6` (`n = 12 * k ≥ 72`). -/
theorem twelve_k_merge_ge6 (k : Nat) (hk : 6 ≤ k) :
    ∃ L_end R_end : Int,
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) (-1) L_end ∧
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) 4 R_end ∧
      R_end ≤ L_end ∧
      -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ L_end := by
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hpar with heven | hodd
  · have hk_eq : k = 2 * (k / 2) + 0 := by omega
    rw [hk_eq]
    exact merge_of_chain_and_terminal 0 3 evenRegimes termEvenGroups even_valid term_even_ok (k / 2) (by omega)
  · have hk_eq : k = 2 * (k / 2) + 1 := by omega
    rw [hk_eq]
    exact merge_of_chain_and_terminal 1 3 oddRegimes termOddGroups odd_valid term_odd_ok (k / 2) (by omega)

end SelfBanningRowsOpeningRunDeparture
