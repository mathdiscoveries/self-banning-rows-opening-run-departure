/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Periodicity
public import SelfBanningRowsOpeningRunDeparture.SmallResidues
public import SelfBanningRowsOpeningRunDeparture.FourthSymbol
public import SelfBanningRowsOpeningRunDeparture.FourthCorridor
public import SelfBanningRowsOpeningRunDeparture.TwelveKBase

/-!
# Unconditional Fourth-Symbol Bridge & Negative-Corridor Transfer (`CorridorBridge`)

Connects `Periodicity`, `SmallResidues`, `FourthSymbol`, `FourthCorridor`, and `TwelveKBase`:
1. Discharges the lower-symbol hypotheses of `FourthSymbol` unconditionally for all `n = 6 * k`
   (`k ≥ 1`), giving `fourth_symbol_iff`, `rowProj_four_least_period`, `alignedMultiple_opening_four`,
   and `six_mod_twelve_no_fifth`.
2. Proves `corridorOffsetAux` / `fourthCorridorV` match `FourthSymbol.schedOff (2 * k)` across
   the entire negative corridor `1 ≤ s ≤ 30 * k - 1` for all `k ≥ 3`.
3. Defines the exact `P₄(12 * k)`-periodic occupancy `occ4Periodic12 k : Int → Bool`, proves
   it equals `occ4Cf k` on `[-(30 * k - 1) * (4 * k + 1) * (12 * k + 1), -1]`, and transfers
   any `occ4Cf` backward-chain merger into `selfBanningRow (12 * k) (Q + 4) ≠ 12 * k + 4`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### 1. Unconditional fourth-symbol characterization & `n ≡ 6 (mod 12)` exclusion -/

theorem lower_h1_six (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t :=
  first_symbol_iff (6 * k) (by omega) t

theorem lower_h2_six (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    selfBanningRow (6 * k) t = 6 * k + 1 ↔ occ2 k (t / (6 * k + 1)) (t % (6 * k + 1)) := by
  simpa [isSecondPos, occ2] using second_symbol_iff (6 * k) (by omega) t

theorem lower_h3_six (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    selfBanningRow (6 * k) t = 6 * k + 2 ↔ occ3 k (t / (6 * k + 1)) (t % (6 * k + 1)) := by
  have h := third_symbol_iff (3 * k) (by omega) t
  have h6 : 2 * (3 * k) = 6 * k := by omega
  rw [h6] at h
  simpa [isThirdPos, occ3, h6] using h

theorem fourth_symbol_iff (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    selfBanningRow (6 * k) t = 6 * k + 3 ↔ isFourthPos k t :=
  fourth_symbol_iff_of_lower k hk (lower_h1_six k hk) (lower_h2_six k hk) (lower_h3_six k hk) t

theorem rowProj_four_periodic (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    rowProj (6 * k) 4 (t + (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) = rowProj (6 * k) 4 t :=
  rowProj_four_periodic_of_lower k hk (lower_h1_six k hk) (lower_h2_six k hk) (lower_h3_six k hk) t

theorem rowProj_four_least_period (k : Nat) (hk : 1 ≤ k) :
    IsLeastEventualPeriod (rowProj (6 * k) 4) ((6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1)) :=
  rowProj_four_least_period_of_lower k hk (lower_h1_six k hk) (lower_h2_six k hk) (lower_h3_six k hk)

theorem alignedMultiple_opening_four (k : Nat) (hk : 1 ≤ k) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) (s : Nat) (hs : s < 4) :
    selfBanningRow (6 * k) (Q + s) = 6 * k + s := by
  rw [alignedMultiple_opening_four_of_lower k hk (lower_h1_six k hk) (lower_h2_six k hk)
    (lower_h3_six k hk) hQ hs]
  exact opening_run (6 * k) s (by omega)

theorem six_mod_twelve_no_fifth (k : Nat) (hk : 1 ≤ k) (hodd : k % 2 = 1) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow (6 * k)) Q) :
    selfBanningRow (6 * k) (Q + 4) ≠ 6 * k + 4 :=
  six_mod_twelve_no_fifth_of_lower k hk hodd (lower_h1_six k hk) (lower_h2_six k hk)
    (lower_h3_six k hk) Q hQ

/-! ### 2. Matching `FourthCorridor` to `FourthSymbol.schedOff (2 * k)` -/

private theorem corridorHit_iff_hit (k q i v : Nat) (hi : i < 4 * k) :
    corridorHit k q i v ↔ hit (2 * k) q i v := by
  have h1 : 6 * (2 * k) = 12 * k := by omega
  have h2 : 3 * (2 * k) = 6 * k := by omega
  have h3 : 2 * (2 * k) = 4 * k := by omega
  unfold corridorHit corridorHit2 corridorHit3 occ2_12 occ3_12 hit hit2 hit3 occ2 occ3
  dsimp only
  simp only [h1, h2, h3, hi, true_and]

private theorem corridorStepV_eq_groupStepV (k q i v : Nat) (hi : i < 4 * k)
    (hv1 : 1 ≤ v) (hres : groupStepV (2 * k) q i v ≤ 3) :
    corridorStepV k q i v = groupStepV (2 * k) q i v := by
  have hiff : ∀ w, corridorHit k q i w ↔ hit (2 * k) q i w := fun w => corridorHit_iff_hit k q i w hi
  exact corridorStepV_eq_of_spec k q i v (groupStepV (2 * k) q i v)
    (groupStepV_ge (2 * k) q i v)
    (fun w hw1 hw2 => (hiff w).2 (groupStepV_between_hit hw1 hw2))
    (fun hc => groupStepV_not_hit hv1 hres ((hiff _).1 hc))

private theorem corridorOffsetAux_eq_groupOffsetAux (k q pre i : Nat)
    (hi : i < 4 * k) (hpre1 : 1 ≤ pre)
    (hbound : ∀ j, j ≤ i → groupOffsetAux (2 * k) q pre j ≤ 3) :
    corridorOffsetAux k q pre i = groupOffsetAux (2 * k) q pre i := by
  induction i with
  | zero =>
    unfold corridorOffsetAux groupOffsetAux
    exact corridorStepV_eq_groupStepV k q 0 pre hi hpre1 (hbound 0 (Nat.le_refl 0))
  | succ i ih =>
    unfold corridorOffsetAux groupOffsetAux
    rw [ih (by omega) (fun j hj => hbound j (by omega))]
    have hge : 1 ≤ groupOffsetAux (2 * k) q pre i :=
      Nat.le_trans hpre1 (groupOffsetAux_ge (2 * k) q pre i)
    exact corridorStepV_eq_groupStepV k q (i + 1) (groupOffsetAux (2 * k) q pre i)
      hi hge (hbound (i + 1) (Nat.le_refl _))

theorem schedOff_eq_fourthCorridorV (k s i : Nat) (hk : 3 ≤ k)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 30 * k - 1) (hi : i < 4 * k) :
    schedOff (2 * k) ((12 * k + 1) * (6 * k + 1) - s) i = fourthCorridorV k s i := by
  have hk2 : 1 ≤ 2 * k := by omega
  have hstep : ∀ g : Nat, schedPre (2 * k) (g + 1) = corridorCarry k g (schedPre (2 * k) g) := by
    intro g
    have hinv := sched_invariant (2 * k) hk2 g
    have hpre1 : 1 ≤ schedPre (2 * k) g := by rcases hinv.1 with h | h <;> omega
    have hmono : ∀ j, j ≤ 4 * k - 1 →
        groupOffsetAux (2 * k) (g * (4 * k + 1)) (schedPre (2 * k) g) j ≤ 3 := by
      intro j hj
      have hm := groupOffsetAux_mono (2 * k) (g * (4 * k + 1)) (schedPre (2 * k) g) hj
      have h2k : 2 * (2 * k) = 4 * k := by omega
      have h3 := hinv.2
      unfold schedOff at h3
      rw [h2k] at h3
      omega
    have heq := corridorOffsetAux_eq_groupOffsetAux k (g * (4 * k + 1)) (schedPre (2 * k) g)
      (4 * k - 1) (by omega) hpre1 hmono
    unfold corridorCarry
    rw [heq]
    change groupCarry (2 * k) g (schedPre (2 * k) g) = _
    unfold groupCarry
    have h2k : 2 * (2 * k) = 4 * k := by omega
    rw [h2k]
  have h30 : schedPre (2 * k) ((12 * k + 1) * (6 * k + 1) - 30 * k) = 1 ∨
      schedPre (2 * k) ((12 * k + 1) * (6 * k + 1) - 30 * k) = 2 :=
    (sched_invariant (2 * k) hk2 _).1
  have hcor := corridor_offset_of_any_start k hk (schedPre (2 * k)) h30 hstep s i hs1 hs2 hi
  have hinv := sched_invariant (2 * k) hk2 ((12 * k + 1) * (6 * k + 1) - s)
  have hpre1 : 1 ≤ schedPre (2 * k) ((12 * k + 1) * (6 * k + 1) - s) := by
    rcases hinv.1 with h | h <;> omega
  have hmono : ∀ j, j ≤ i →
      groupOffsetAux (2 * k) (((12 * k + 1) * (6 * k + 1) - s) * (4 * k + 1))
        (schedPre (2 * k) ((12 * k + 1) * (6 * k + 1) - s)) j ≤ 3 := by
    intro j hj
    have hm := groupOffsetAux_mono (2 * k) (((12 * k + 1) * (6 * k + 1) - s) * (4 * k + 1))
      (schedPre (2 * k) ((12 * k + 1) * (6 * k + 1) - s)) (by omega : j ≤ 4 * k - 1)
    have h2k : 2 * (2 * k) = 4 * k := by omega
    have h3 := hinv.2
    unfold schedOff at h3
    rw [h2k] at h3
    omega
  rw [← hcor, corridorOffsetAux_eq_groupOffsetAux k _ _ i hi hpre1 hmono]
  unfold schedOff
  have h2k : 2 * (2 * k) = 4 * k := by omega
  rw [h2k]

theorem fourthCorridorVInt_eq_nat (k s i : Nat) :
    fourthCorridorVInt k (s : Int) (i : Int) = (fourthCorridorV k s i : Int) := by
  unfold fourthCorridorVInt fourthCorridorV
  have hdiv : (s : Int) / 3 = ((s / 3 : Nat) : Int) := by omega
  have hmod : (s : Int) % 3 = ((s % 3 : Nat) : Int) := by omega
  dsimp only
  rw [hdiv, hmod]
  generalize (s / 3) = p
  by_cases hr0 : s % 3 = 0
  · simp only [hr0, ↓reduceIte]
    by_cases h1 : p ≤ 4 * k + 1
    · have h1' : (p : Int) ≤ 4 * (k : Int) + 1 := by omega
      simp only [h1, h1', ↓reduceIte]; rfl
    · have h1' : ¬ ((p : Int) ≤ 4 * (k : Int) + 1) := by omega
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : p ≤ 6 * k
      · have h2' : (p : Int) ≤ 6 * (k : Int) := by omega
        simp only [h2, h2', ↓reduceIte]
        by_cases h3 : 12 * k + 3 - 2 * p ≤ i
        · have h3' : 12 * (k : Int) + 3 - 2 * (p : Int) ≤ (i : Int) := by omega
          simp only [h3, h3', ↓reduceIte]; rfl
        · have h3' : ¬ (12 * (k : Int) + 3 - 2 * (p : Int) ≤ (i : Int)) := by omega
          simp only [h3, h3', ↓reduceIte]; rfl
      · have h2' : ¬ ((p : Int) ≤ 6 * (k : Int)) := by omega
        simp only [h2, h2', ↓reduceIte]
        by_cases h3 : p ≤ 8 * k + 1
        · have h3' : (p : Int) ≤ 8 * (k : Int) + 1 := by omega
          simp only [h3, h3', ↓reduceIte]; rfl
        · have h3' : ¬ ((p : Int) ≤ 8 * (k : Int) + 1) := by omega
          simp only [h3, h3', ↓reduceIte]
          by_cases h4 : 12 * k + 1 - p ≤ i
          · by_cases h4' : 12 * (k : Int) + 1 - (p : Int) ≤ (i : Int)
            · simp only [h4, h4', ↓reduceIte]; rfl
            · omega
          · have h4' : ¬ (12 * (k : Int) + 1 - (p : Int) ≤ (i : Int)) := by omega
            simp only [h4, h4', ↓reduceIte]; rfl
  · have hr0' : ¬ (((s % 3 : Nat) : Int) = 0) := by omega
    simp only [hr0, hr0', ↓reduceIte]
    by_cases hr1 : s % 3 = 1
    · simp only [hr1, ↓reduceIte]
      by_cases h0 : p = 0
      · simp only [h0, ↓reduceIte]; rfl
      · have h0' : ¬ ((p : Int) = 0) := by omega
        simp only [h0, h0', ↓reduceIte]
        by_cases h1 : p ≤ 2 * k
        · have h1' : (p : Int) ≤ 2 * (k : Int) := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases hc : 4 * k - 2 * p ≤ i
          · have hc' : 4 * (k : Int) - 2 * (p : Int) ≤ (i : Int) := by omega
            simp only [hc, hc', ↓reduceIte]; rfl
          · have hc' : ¬ (4 * (k : Int) - 2 * (p : Int) ≤ (i : Int)) := by omega
            simp only [hc, hc', ↓reduceIte]; rfl
        · have h1' : ¬ ((p : Int) ≤ 2 * (k : Int)) := by omega
          simp only [h1, h1', ↓reduceIte]
          by_cases h2 : p ≤ 4 * k
          · have h2' : (p : Int) ≤ 4 * (k : Int) := by omega
            simp only [h2, h2', ↓reduceIte]
            by_cases hc : 4 * k - p ≤ i
            · have hc' : 4 * (k : Int) - (p : Int) ≤ (i : Int) := by omega
              simp only [hc, hc', ↓reduceIte]; rfl
            · have hc' : ¬ (4 * (k : Int) - (p : Int) ≤ (i : Int)) := by omega
              simp only [hc, hc', ↓reduceIte]; rfl
          · have h2' : ¬ ((p : Int) ≤ 4 * (k : Int)) := by omega
            simp only [h2, h2', ↓reduceIte]
            by_cases h3 : p ≤ 6 * k + 1
            · have h3' : (p : Int) ≤ 6 * (k : Int) + 1 := by omega
              simp only [h3, h3', ↓reduceIte]; rfl
            · have h3' : ¬ ((p : Int) ≤ 6 * (k : Int) + 1) := by omega
              simp only [h3, h3', ↓reduceIte]
              by_cases h4 : p ≤ 8 * k + 1
              · have h4' : (p : Int) ≤ 8 * (k : Int) + 1 := by omega
                simp only [h4, h4', ↓reduceIte]
                by_cases hc1 : i < 16 * k + 2 - 2 * p
                · have hc1' : (i : Int) < 16 * (k : Int) + 2 - 2 * (p : Int) := by omega
                  simp only [hc1, hc1', ↓reduceIte]; rfl
                · have hc1' : ¬ ((i : Int) < 16 * (k : Int) + 2 - 2 * (p : Int)) := by omega
                  simp only [hc1, hc1', ↓reduceIte]
                  by_cases hc2 : i < 10 * k - p
                  · have hc2' : (i : Int) < 10 * (k : Int) - (p : Int) := by omega
                    simp only [hc2, hc2', ↓reduceIte]; rfl
                  · have hc2' : ¬ ((i : Int) < 10 * (k : Int) - (p : Int)) := by omega
                    simp only [hc2, hc2', ↓reduceIte]; rfl
              · have h4' : ¬ ((p : Int) ≤ 8 * (k : Int) + 1) := by omega
                simp only [h4, h4', ↓reduceIte]; rfl
    · have hr1' : ¬ (((s % 3 : Nat) : Int) = 1) := by omega
      simp only [hr1, hr1', ↓reduceIte]
      by_cases h1 : p ≤ 2 * k
      · have h1' : (p : Int) ≤ 2 * (k : Int) := by omega
        simp only [h1, h1', ↓reduceIte]; rfl
      · have h1' : ¬ ((p : Int) ≤ 2 * (k : Int)) := by omega
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : p ≤ 4 * k
        · have h2' : (p : Int) ≤ 4 * (k : Int) := by omega
          simp only [h2, h2', ↓reduceIte]
          by_cases hc : 8 * k - 2 * p ≤ i
          · have hc' : 8 * (k : Int) - 2 * (p : Int) ≤ (i : Int) := by omega
            simp only [hc, hc', ↓reduceIte]; rfl
          · have hc' : ¬ (8 * (k : Int) - 2 * (p : Int) ≤ (i : Int)) := by omega
            simp only [hc, hc', ↓reduceIte]; rfl
        · have h2' : ¬ ((p : Int) ≤ 4 * (k : Int)) := by omega
          simp only [h2, h2', ↓reduceIte]
          by_cases h3 : p ≤ 8 * k
          · have h3' : (p : Int) ≤ 8 * (k : Int) := by omega
            simp only [h3, h3', ↓reduceIte]
            by_cases hc : 8 * k - p ≤ i
            · have hc' : 8 * (k : Int) - (p : Int) ≤ (i : Int) := by omega
              simp only [hc, hc', ↓reduceIte]; rfl
            · have hc' : ¬ (8 * (k : Int) - (p : Int) ≤ (i : Int)) := by omega
              simp only [hc, hc', ↓reduceIte]; rfl
          · have h3' : ¬ ((p : Int) ≤ 8 * (k : Int)) := by omega
            simp only [h3, h3', ↓reduceIte]
            by_cases h4 : p = 8 * k + 1
            · have h4' : ((8 * k + 1 : Nat) : Int) = 8 * (k : Int) + 1 := by omega
              simp only [h4, h4', ↓reduceIte]; rfl
            · have h4' : ¬ ((p : Int) = 8 * (k : Int) + 1) := by omega
              simp only [h4, h4', ↓reduceIte]
              by_cases hc : 20 * k + 2 - 2 * p ≤ i
              · by_cases hc' : 20 * (k : Int) + 2 - 2 * (p : Int) ≤ (i : Int)
                · simp only [hc, hc', ↓reduceIte]; rfl
                · omega
              · have hc' : ¬ (20 * (k : Int) + 2 - 2 * (p : Int) ≤ (i : Int)) := by omega
                simp only [hc, hc', ↓reduceIte]; rfl

/-! ### 3. Periodic 4-symbol occupancy `occ4Periodic12` and corridor agreement -/

def P4_12 (k : Nat) : Nat := (12 * k + 1) ^ 2 * (6 * k + 1) * (4 * k + 1)

def occ4Periodic12 (k : Nat) (x : Int) : Bool :=
  let P := P4_12 k
  let t : Nat := (x % (P : Int)).toNat
  let m := 12 * k + 1
  let q := t / m
  let r := t % m
  decide (r = 0) || occ2B (2 * k) q r || occ3B (2 * k) q r || isFourthPosB (2 * k) t

theorem P4_12_pos (k : Nat) : 0 < P4_12 k := by
  unfold P4_12
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by omega)

theorem occ4Periodic12_periodic (k : Nat) (x : Int) :
    occ4Periodic12 k (x + (P4_12 k : Int)) = occ4Periodic12 k x := by
  unfold occ4Periodic12
  dsimp only
  have hmod : (x + (P4_12 k : Int)) % (P4_12 k : Int) = x % (P4_12 k : Int) := by
    rw [Int.add_emod_right]
  rw [hmod]

theorem occ4Periodic12_match (k : Nat) (hk : 1 ≤ k) (t : Nat) :
    occ4Periodic12 k (t : Int) = true ↔ selfBanningRow (12 * k) t < 12 * k + 4 := by
  have h12 : 6 * (2 * k) = 12 * k := by omega
  have hPeq : P4_12 k = (6 * (2 * k) + 1) ^ 2 * (3 * (2 * k) + 1) * (2 * (2 * k) + 1) := by
    unfold P4_12
    have e1 : 6 * (2 * k) + 1 = 12 * k + 1 := by omega
    have e2 : 3 * (2 * k) + 1 = 6 * k + 1 := by omega
    have e3 : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
    rw [e1, e2, e3]
  have hPpos : 0 < P4_12 k := P4_12_pos k
  have htoNat : ((t : Int) % (P4_12 k : Int)).toNat = t % P4_12 k := by omega
  have hproj : rowProj (12 * k) 4 (t % P4_12 k) = rowProj (12 * k) 4 t := by
    have hdiv : t = t % P4_12 k + (t / P4_12 k) * P4_12 k := by
      have := Nat.div_add_mod t (P4_12 k); rw [Nat.mul_comm] at this; omega
    have hper : ∀ s : Nat, rowProj (12 * k) 4 (s + P4_12 k) = rowProj (12 * k) 4 s := by
      intro s
      have := rowProj_four_periodic (2 * k) (by omega) s
      rw [← hPeq, h12] at this; exact this
    have hmul := purePeriod_add_mul hper (t % P4_12 k) (t / P4_12 k)
    rw [← hdiv] at hmul; exact hmul.symm
  have hge := selfBanningRow_ge (12 * k) t
  have hge' := selfBanningRow_ge (12 * k) (t % P4_12 k)
  have hlt_iff : selfBanningRow (12 * k) t < 12 * k + 4 ↔
      selfBanningRow (12 * k) (t % P4_12 k) < 12 * k + 4 := by
    constructor
    · intro hlt
      have h1 : rowProj (12 * k) 4 t = selfBanningRow (12 * k) t := by
        unfold rowProj; simp only [hlt, ↓reduceIte]
      rw [← hproj] at h1
      unfold rowProj at h1
      split at h1
      · assumption
      · omega
    · intro hlt
      have h1 : rowProj (12 * k) 4 (t % P4_12 k) = selfBanningRow (12 * k) (t % P4_12 k) := by
        unfold rowProj; simp only [hlt, ↓reduceIte]
      rw [hproj] at h1
      unfold rowProj at h1
      split at h1
      · assumption
      · omega
  rw [hlt_iff]
  unfold occ4Periodic12
  dsimp only
  rw [htoNat]
  let u := t % P4_12 k
  simp only [Bool.or_eq_true, decide_eq_true_eq, occ2B_eq_true_iff, occ3B_eq_true_iff,
    isFourthPosB_eq_true_iff]
  have h1 := lower_h1_six (2 * k) (by omega) u
  have h2 := lower_h2_six (2 * k) (by omega) u
  have h3 := lower_h3_six (2 * k) (by omega) u
  have h4 := fourth_symbol_iff (2 * k) (by omega) u
  rw [h12] at h1 h2 h3 h4
  constructor
  · intro h
    rcases h with ((h1' | h2') | h3') | h4'
    · have : selfBanningRow (12 * k) u = 12 * k := h1.2 (Nat.dvd_of_mod_eq_zero h1')
      dsimp only [u] at this; omega
    · have : selfBanningRow (12 * k) u = 12 * k + 1 := h2.2 h2'
      dsimp only [u] at this; omega
    · have : selfBanningRow (12 * k) u = 12 * k + 2 := h3.2 h3'
      dsimp only [u] at this; omega
    · have : selfBanningRow (12 * k) u = 12 * k + 3 := h4.2 h4'
      dsimp only [u] at this; omega
  · intro hlt
    have hcases : selfBanningRow (12 * k) u = 12 * k ∨
        selfBanningRow (12 * k) u = 12 * k + 1 ∨
        selfBanningRow (12 * k) u = 12 * k + 2 ∨
        selfBanningRow (12 * k) u = 12 * k + 3 := by dsimp only [u]; omega
    rcases hcases with heq | heq | heq | heq
    · left; left; left; exact Nat.mod_eq_zero_of_dvd (h1.1 heq)
    · left; left; right; exact h2.1 heq
    · left; right; exact h3.1 heq
    · right; exact h4.1 heq

private theorem occ4Periodic12_eq_occ4Cf_on_corridor (k : Nat) (hk : 3 ≤ k) (x : Int)
    (hlo : -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ x)
    (hhi : x < 0) :
    occ4Periodic12 k x = occ4Cf k x := by
  let m : Nat := 12 * k + 1
  let h1 : Nat := 6 * k + 1
  let c1 : Nat := 4 * k + 1
  let R : Nat := m * h1
  let Qrows : Nat := R * c1
  have hPeq : P4_12 k = m * Qrows := by
    unfold P4_12; dsimp only [m, h1, c1, R, Qrows]
    rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have h30R : 30 * k < R := by
    dsimp only [R, m, h1]
    have h1' : 30 * k < (12 * k + 1) * 3 := by omega
    have h2' : (12 * k + 1) * 3 ≤ (12 * k + 1) * (6 * k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hloP : -(P4_12 k : Int) < x := by
    have h1' : (30 * k - 1) * c1 < Qrows :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by dsimp only [c1]; omega)
    have h2' : (30 * k - 1) * c1 * m < P4_12 k := by
      rw [hPeq, Nat.mul_comm m Qrows]
      exact Nat.mul_lt_mul_of_pos_right h1' (by dsimp only [m]; omega)
    have hcast : (((30 * k - 1) * c1 * m : Nat) : Int) =
        (30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) := by
      rw [Int.natCast_mul, Int.natCast_mul]
      have e1 : ((30 * k - 1 : Nat) : Int) = 30 * (k : Int) - 1 := by omega
      have e2 : (c1 : Int) = 4 * (k : Int) + 1 := by dsimp only [c1]; omega
      have e3 : (m : Int) = 12 * (k : Int) + 1 := by dsimp only [m]; omega
      rw [e1, e2, e3]
    have hltI : (((30 * k - 1) * c1 * m : Nat) : Int) < (P4_12 k : Int) := by omega
    rw [hcast] at hltI
    have hneg : -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) =
        -((30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1)) := by
      rw [Int.neg_mul, Int.neg_mul]
    omega
  -- Write `t = (x % P).toNat = P + x` (so `t = x + m * Qrows`)
  have htEq : ((x % (P4_12 k : Int)).toNat : Int) = x + (P4_12 k : Int) := by
    have hdm := ediv_emod_of_eq (by have := P4_12_pos k; omega : (0 : Int) < (P4_12 k : Int))
      (by omega : 0 ≤ x + (P4_12 k : Int)) (by omega : x + (P4_12 k : Int) < (P4_12 k : Int))
      (show x = (P4_12 k : Int) * (-1) + (x + (P4_12 k : Int)) by rw [Int.mul_neg, Int.mul_one]; omega)
    rw [hdm.2]; omega
  let t : Nat := (x % (P4_12 k : Int)).toNat
  let qI : Int := x / (m : Int)
  let rI : Int := x % (m : Int)
  have hrI0 : 0 ≤ rI := Int.emod_nonneg x (by dsimp only [m]; omega)
  have hrI1 : rI < (m : Int) := Int.emod_lt_of_pos x (by dsimp only [m]; omega)
  have hxEq : x = (m : Int) * qI + rI := by
    dsimp only [qI, rI]; have := Int.emod_def x (m : Int); omega
  have hqIneg : qI < 0 := by
    by_cases h : qI < 0
    · exact h
    · have : (m : Int) * qI ≥ 0 := Int.mul_nonneg (by dsimp only [m]; omega) (by omega)
      omega
  have hqIlo : -((30 * k - 1 : Nat) : Int) * (c1 : Int) ≤ qI := by
    by_cases h : -((30 * k - 1 : Nat) : Int) * (c1 : Int) ≤ qI
    · exact h
    · have hle : qI + 1 ≤ -((30 * k - 1 : Nat) : Int) * (c1 : Int) := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by dsimp only [m]; omega : (0 : Int) ≤ (m : Int))
      rw [Int.mul_add, Int.mul_one] at hmul
      have hcast : (m : Int) * (-((30 * k - 1 : Nat) : Int) * (c1 : Int)) =
          -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) := by
        have e1 : ((30 * k - 1 : Nat) : Int) = 30 * (k : Int) - 1 := by omega
        have e2 : (c1 : Int) = 4 * (k : Int) + 1 := by dsimp only [c1]; omega
        have e3 : (m : Int) = 12 * (k : Int) + 1 := by dsimp only [m]; omega
        rw [e1, e2, e3, Int.neg_mul, Int.mul_neg, Int.neg_mul]
        congr 1
        rw [Int.mul_comm]
      omega
  -- Thus `t / m = Qrows + qI` and `t % m = rI.toNat`
  have htDiv : ((t / m : Nat) : Int) = (Qrows : Int) + qI := by
    have h1' : (t : Int) = (m : Int) * ((Qrows : Int) + qI) + rI := by
      dsimp only [t]; rw [htEq, hxEq, hPeq]
      have hcast : ((m * Qrows : Nat) : Int) = (m : Int) * (Qrows : Int) := by omega
      rw [hcast, Int.mul_add]; omega
    have hdm := ediv_emod_of_eq (by dsimp only [m]; omega : (0 : Int) < (m : Int)) hrI0 hrI1 h1'
    have hnat : ((t / m : Nat) : Int) = (t : Int) / (m : Int) := by omega
    rw [hnat, hdm.1]
  have htMod : ((t % m : Nat) : Int) = rI := by
    have h1' : (t : Int) = (m : Int) * ((Qrows : Int) + qI) + rI := by
      dsimp only [t]; rw [htEq, hxEq, hPeq]
      have hcast : ((m * Qrows : Nat) : Int) = (m : Int) * (Qrows : Int) := by omega
      rw [hcast, Int.mul_add]; omega
    have hdm := ediv_emod_of_eq (by dsimp only [m]; omega : (0 : Int) < (m : Int)) hrI0 hrI1 h1'
    have hnat : ((t % m : Nat) : Int) = (t : Int) % (m : Int) := by omega
    rw [hnat, hdm.2]
  -- Compare each of the 4 symbol conditions!
  have h1_iff : t % m = 0 ↔ rI = 0 := by omega
  have hqModM : ((t / m % m : Nat) : Int) = qI % (m : Int) := by
    have hnat : ((t / m % m : Nat) : Int) = ((t / m : Nat) : Int) % (m : Int) := by omega
    rw [hnat, htDiv]
    have hQm : (Qrows : Int) = (m : Int) * ((h1 * c1 : Nat) : Int) := by
      have : Qrows = m * (h1 * c1) := by dsimp only [Qrows, R]; rw [Nat.mul_assoc]
      rw [this, Int.natCast_mul]
    rw [hQm, Int.add_comm, emod_add_mul_left]
  have h2_iff : occ2 (2 * k) (t / m) (t % m) ↔ rI = 1 + qI % (m : Int) := by
    unfold occ2
    have h12 : 6 * (2 * k) = 12 * k := by omega
    have hlt : qI % (m : Int) < (m : Int) := Int.emod_lt_of_pos qI (by dsimp only [m]; omega)
    have h0 : 0 ≤ qI % (m : Int) := Int.emod_nonneg qI (by dsimp only [m]; omega)
    rw [h12]
    change t / m % m < 12 * k ∧ t % m = 1 + t / m % m ↔ rI = 1 + qI % (m : Int)
    constructor
    · intro ⟨_, heq⟩; omega
    · intro heq; exact ⟨by omega, by omega⟩
  have h3_iff : occ3 (2 * k) (t / m) (t % m) ↔
      (qI % (h1 : Int) < 6 * (k : Int) ∧
        rI = 1 + 2 * (qI % (h1 : Int)) +
          (if ((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧
              (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))
           then 1 else 0)) := by
    unfold occ3
    have h12 : 6 * (2 * k) = 12 * k := by omega
    have h6 : 3 * (2 * k) = 6 * k := by omega
    rw [h12, h6]
    change (t / m % R % h1 < 6 * k ∧
      t % m = 1 + 2 * (t / m % R % h1) +
        if t / m % R / h1 % 2 = 0 ∧ t / m % R / h1 ≤ 2 * (t / m % R % h1) then 1 else 0) ↔ _
    -- Since `R = m * h1` divides `Qrows`, `(t / m) % R = (qI % R).toNat`
    have hqR_int : ((t / m % R : Nat) : Int) = qI % (R : Int) := by
      have hnat : ((t / m % R : Nat) : Int) = ((t / m : Nat) : Int) % (R : Int) := by omega
      rw [hnat, htDiv]
      have hQR : (Qrows : Int) = (R : Int) * (c1 : Int) := by
        dsimp only [Qrows]; rw [Int.natCast_mul]
      rw [hQR, Int.add_comm, emod_add_mul_left]
    have hjEq : ((t / m % R % h1 : Nat) : Int) = qI % (h1 : Int) := by
      have h1' : ((t / m % R % h1 : Nat) : Int) = ((t / m % R : Nat) : Int) % (h1 : Int) := by omega
      rw [h1', hqR_int]
      have hdef := Int.emod_def qI (R : Int)
      have hRm : (R : Int) = (h1 : Int) * (m : Int) := by
        dsimp only [R]; rw [Int.natCast_mul, Int.mul_comm]
      have hqEq : qI = qI % (R : Int) + (h1 : Int) * ((m : Int) * (qI / (R : Int))) := by
        rw [← Int.mul_assoc, ← hRm]; omega
      have h2 := congrArg (· % (h1 : Int)) hqEq
      rw [emod_add_mul_left] at h2
      exact h2.symm
    have hbEq : ((t / m % R / h1 : Nat) : Int) = (qI / (h1 : Int)) % (m : Int) := by
      have h1' : ((t / m % R / h1 : Nat) : Int) = ((t / m % R : Nat) : Int) / (h1 : Int) := by omega
      rw [h1', hqR_int]
      have hdef := Int.emod_def qI (R : Int)
      have hRm : (R : Int) = (h1 : Int) * (m : Int) := by
        dsimp only [R]; rw [Int.natCast_mul, Int.mul_comm]
      have hqDiv : qI / (h1 : Int) = (qI % (R : Int)) / (h1 : Int) + (m : Int) * (qI / (R : Int)) := by
        have hqEq : qI = qI % (R : Int) + (h1 : Int) * ((m : Int) * (qI / (R : Int))) := by
          rw [← Int.mul_assoc, ← hRm]; omega
        have h2 := congrArg (· / (h1 : Int)) hqEq
        rw [ediv_add_mul_left (by dsimp only [h1]; omega)] at h2
        exact h2
      have hRpos : (0 : Int) < (R : Int) := by
        dsimp only [R, m, h1]; have := Nat.mul_pos (by omega : 0 < 12 * k + 1) (by omega : 0 < 6 * k + 1); omega
      have hb0 : 0 ≤ (qI % (R : Int)) / (h1 : Int) :=
        Int.ediv_nonneg (Int.emod_nonneg qI (by omega)) (by dsimp only [h1]; omega)
      have hb1 : (qI % (R : Int)) / (h1 : Int) < (m : Int) := by
        have hlt := Int.emod_lt_of_pos qI hRpos
        have hd := Int.emod_def (qI % (R : Int)) (h1 : Int)
        have h0 : 0 ≤ (qI % (R : Int)) % (h1 : Int) := Int.emod_nonneg (qI % (R : Int)) (by dsimp only [h1]; omega)
        by_cases hlt' : (qI % (R : Int)) / (h1 : Int) < (m : Int)
        · exact hlt'
        · have hge := Int.mul_le_mul_of_nonneg_left (by omega : (m : Int) ≤ (qI % (R : Int)) / (h1 : Int))
            (by dsimp only [h1]; omega : (0 : Int) ≤ (h1 : Int))
          rw [← hRm] at hge; omega
      rw [hqDiv, emod_add_mul_left, (ediv_emod_of_eq (by dsimp only [m]; omega) hb0 hb1
        (show (qI % (R : Int)) / (h1 : Int) = (m : Int) * 0 + (qI % (R : Int)) / (h1 : Int) by simp)).2]
    have hcond : (t / m % R / h1 % 2 = 0 ∧ t / m % R / h1 ≤ 2 * (t / m % R % h1)) ↔
        (((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧ (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))) := by
      omega
    constructor
    · intro ⟨hlt, heq⟩
      refine ⟨by omega, ?_⟩
      by_cases hc : t / m % R / h1 % 2 = 0 ∧ t / m % R / h1 ≤ 2 * (t / m % R % h1)
      · have hc' := hcond.1 hc
        simp only [hc.1, hc.2, and_self, ↓reduceIte] at heq
        simp only [hc'.1, hc'.2, and_self, ↓reduceIte]; omega
      · have hc' : ¬ (((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧ (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))) :=
          fun h => hc (hcond.2 h)
        simp only [hc, ↓reduceIte] at heq
        simp only [hc', ↓reduceIte]; omega
    · intro ⟨hlt, heq⟩
      refine ⟨by omega, ?_⟩
      by_cases hc : t / m % R / h1 % 2 = 0 ∧ t / m % R / h1 ≤ 2 * (t / m % R % h1)
      · have hc' := hcond.1 hc
        simp only [hc'.1, hc'.2, and_self, ↓reduceIte] at heq
        simp only [hc.1, hc.2, and_self, ↓reduceIte]; omega
      · have hc' : ¬ (((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧ (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))) :=
          fun h => hc (hcond.2 h)
        simp only [hc', ↓reduceIte] at heq
        simp only [hc, ↓reduceIte]; omega
  have h4_iff : isFourthPos (2 * k) t ↔
      (qI % (c1 : Int) < 4 * (k : Int) ∧
        rI = 3 * (qI % (c1 : Int)) + fourthCorridorVInt k (-(qI / (c1 : Int))) (qI % (c1 : Int))) := by
    unfold isFourthPos
    have h12 : 6 * (2 * k) = 12 * k := by omega
    have h4 : 2 * (2 * k) = 4 * k := by omega
    rw [h12, h4]
    change (t / m % c1 < 4 * k ∧ t % m = 3 * (t / m % c1) + schedOff (2 * k) (t / m / c1) (t / m % c1)) ↔ _
    -- Write `qI = -s * c1 + i4` where `s = (-(qI / c1)).toNat ∈ [1, 30k-1]`
    have hc1pos : (0 : Int) < (c1 : Int) := by dsimp only [c1]; omega
    have hsNeg : qI / (c1 : Int) < 0 := by
      have hd := Int.emod_def qI (c1 : Int)
      have h0 := Int.emod_nonneg qI (Int.ne_of_gt hc1pos)
      by_cases h : qI / (c1 : Int) < 0
      · exact h
      · have := Int.mul_nonneg (by omega : (0 : Int) ≤ (c1 : Int)) (by omega : 0 ≤ qI / (c1 : Int))
        omega
    have hsLo : -((30 * k - 1 : Nat) : Int) ≤ qI / (c1 : Int) := by
      have hd := Int.emod_def qI (c1 : Int)
      have h1' := Int.emod_lt_of_pos qI hc1pos
      by_cases h : -((30 * k - 1 : Nat) : Int) ≤ qI / (c1 : Int)
      · exact h
      · have hle : qI / (c1 : Int) + 1 ≤ -((30 * k - 1 : Nat) : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ (c1 : Int))
        rw [Int.mul_add, Int.mul_one, Int.mul_comm (c1 : Int) (-((30 * k - 1 : Nat) : Int))] at hmul
        omega
    let sNat : Nat := (-(qI / (c1 : Int))).toNat
    have hsNatEq : (sNat : Int) = -(qI / (c1 : Int)) := by dsimp only [sNat]; omega
    have hs1 : 1 ≤ sNat := by dsimp only [sNat]; omega
    have hs2 : sNat ≤ 30 * k - 1 := by dsimp only [sNat]; omega
    have hdivC1 : t / m / c1 = R - sNat := by
      have hnat : ((t / m / c1 : Nat) : Int) = ((t / m : Nat) : Int) / (c1 : Int) := by omega
      rw [htDiv] at hnat
      have hQc : (Qrows : Int) = (c1 : Int) * (R : Int) := by
        dsimp only [Qrows]; rw [Int.natCast_mul, Int.mul_comm]
      rw [hQc, Int.add_comm, ediv_add_mul_left (by dsimp only [c1]; omega)] at hnat
      omega
    have hmodC1 : ((t / m % c1 : Nat) : Int) = qI % (c1 : Int) := by
      have hnat : ((t / m % c1 : Nat) : Int) = ((t / m : Nat) : Int) % (c1 : Int) := by omega
      rw [htDiv] at hnat
      have hQc : (Qrows : Int) = (c1 : Int) * (R : Int) := by
        dsimp only [Qrows]; rw [Int.natCast_mul, Int.mul_comm]
      rw [hQc, Int.add_comm, emod_add_mul_left] at hnat
      exact hnat
    constructor
    · intro ⟨hi4, heq⟩
      have hv := schedOff_eq_fourthCorridorV k sNat (t / m % c1) hk hs1 hs2 hi4
      have hvi := fourthCorridorVInt_eq_nat k sNat (t / m % c1)
      rw [hdivC1, hv] at heq
      rw [← hsNatEq, ← hmodC1, hvi]
      exact ⟨by omega, by omega⟩
    · intro ⟨hi4, heq⟩
      have hi4Nat : t / m % c1 < 4 * k := by omega
      have hv := schedOff_eq_fourthCorridorV k sNat (t / m % c1) hk hs1 hs2 hi4Nat
      have hvi := fourthCorridorVInt_eq_nat k sNat (t / m % c1)
      rw [hdivC1, hv]
      rw [← hsNatEq, ← hmodC1, hvi] at heq
      exact ⟨hi4Nat, by omega⟩
  -- Now both booleans are identical!
  have hlhs : occ4Periodic12 k x = true ↔
      rI = 0 ∨ rI = 1 + qI % (m : Int) ∨
      (qI % (h1 : Int) < 6 * (k : Int) ∧
        rI = 1 + 2 * (qI % (h1 : Int)) +
          (if ((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧
              (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))
           then 1 else 0)) ∨
      (qI % (c1 : Int) < 4 * (k : Int) ∧
        rI = 3 * (qI % (c1 : Int)) + fourthCorridorVInt k (-(qI / (c1 : Int))) (qI % (c1 : Int))) := by
    unfold occ4Periodic12
    dsimp only
    simp only [Bool.or_eq_true, decide_eq_true_eq, occ2B_eq_true_iff, occ3B_eq_true_iff,
      isFourthPosB_eq_true_iff]
    change (((t % m = 0 ∨ occ2 (2 * k) (t / m) (t % m)) ∨ occ3 (2 * k) (t / m) (t % m)) ∨
      isFourthPos (2 * k) t) ↔ _
    rw [h1_iff, h2_iff, h3_iff, h4_iff]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hrhs : occ4Cf k x = true ↔
      rI = 0 ∨ rI = 1 + qI % (m : Int) ∨
      (qI % (h1 : Int) < 6 * (k : Int) ∧
        rI = 1 + 2 * (qI % (h1 : Int)) +
          (if ((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧
              (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))
           then 1 else 0)) ∨
      (qI % (c1 : Int) < 4 * (k : Int) ∧
        rI = 3 * (qI % (c1 : Int)) + fourthCorridorVInt k (-(qI / (c1 : Int))) (qI % (c1 : Int))) := by
    constructor
    · intro ht
      by_cases c1' : rI = 0
      · exact Or.inl c1'
      · by_cases c2' : rI = 1 + qI % (m : Int)
        · exact Or.inr (Or.inl c2')
        · by_cases c3' : qI % (h1 : Int) < 6 * (k : Int) ∧
              rI = 1 + 2 * (qI % (h1 : Int)) +
                (if ((qI / (h1 : Int)) % (m : Int)) % 2 = 0 ∧
                    (qI / (h1 : Int)) % (m : Int) ≤ 2 * (qI % (h1 : Int))
                 then 1 else 0)
          · exact Or.inr (Or.inr (Or.inl c3'))
          · by_cases c4' : qI % (c1 : Int) < 4 * (k : Int) ∧
                rI = 3 * (qI % (c1 : Int)) + fourthCorridorVInt k (-(qI / (c1 : Int))) (qI % (c1 : Int))
            · exact Or.inr (Or.inr (Or.inr c4'))
            · have hf := occ4Cf_eq_false_of_ne (rfl : x / (12 * (k : Int) + 1) = qI)
                (rfl : x % (12 * (k : Int) + 1) = rI) c1' c2' c3' c4'
              rw [hf] at ht; cases ht
    · intro h
      rcases h with c1' | c2' | c3' | c4'
      · exact occ4Cf_eq_true_of_s1 c1'
      · exact occ4Cf_eq_true_of_s2 rfl rfl c2'
      · exact occ4Cf_eq_true_of_s3 rfl rfl c3'
      · exact occ4Cf_eq_true_of_s4 rfl rfl c4'
  cases hA : occ4Periodic12 k x <;> cases hB : occ4Cf k x
  · rfl
  · exfalso; have := hlhs.2 (hrhs.1 hB); rw [hA] at this; cases this
  · exfalso; have := hrhs.2 (hlhs.1 hA); rw [hB] at this; cases this
  · rfl

/-! ### 4. Corridor merge transfer: `IsBIter12 (occ4Cf k)` → `a_{12k}(Q + 4) ≠ 12k + 4` -/

private theorem bIter12_to_seq {occ : Int → Bool} {E : Int} {J : Nat} {t0 tJ : Int}
    (h : IsBIter12 occ E J t0 tJ) :
    ∃ seq : Nat → Int, seq 0 = t0 ∧ seq J = tJ ∧
      ∀ j : Nat, j < J → IsBStep12 occ E (seq j) (seq (j + 1)) := by
  induction J generalizing tJ with
  | zero =>
    simp only [IsBIter12] at h
    exact ⟨fun _ => t0, rfl, h.symm, fun j hj => by omega⟩
  | succ N ih =>
    rcases h with ⟨tprev, hprev, hstep⟩
    rcases ih hprev with ⟨seq, h0, hN, hsteps⟩
    refine ⟨fun i => if i = N + 1 then tJ else seq i, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro j hj
      by_cases hjeq : j = N
      · rw [hjeq]
        have hne : ¬ (N = N + 1) := by omega
        simp only [hne, ↓reduceIte, hN]
        exact hstep
      · have hj1 : j ≠ N + 1 := by omega
        have hj2 : j + 1 ≠ N + 1 := by omega
        simp only [hj1, hj2, ↓reduceIte]
        exact hsteps j (by omega)

private theorem seq_mono_le {occ : Int → Bool} {E : Int} {J : Nat} {seq : Nat → Int}
    (hE : 0 < E) (hsteps : ∀ j : Nat, j < J → IsBStep12 occ E (seq j) (seq (j + 1)))
    {i j : Nat} (hij : i ≤ j) (hjJ : j ≤ J) : seq j ≤ seq i := by
  have hdiff : ∀ d : Nat, i + d ≤ J → seq (i + d) ≤ seq i := by
    intro d
    induction d with
    | zero => intro _; exact Int.le_refl _
    | succ d ih =>
      intro hle
      have h1 := ih (by omega)
      have hs := (hsteps (i + d) (by omega)).2.1
      have hidx : i + (d + 1) = (i + d) + 1 := by omega
      rw [hidx]; omega
  have heq : i + (j - i) = j := by omega
  simpa [heq] using hdiff (j - i) (by omega)

private theorem bIter12_mono_local {occ : Int → Bool} {E : Int} {n : Nat} {t0 t0' t1 t1' : Int}
    (hle : t0 ≤ t0') (h1 : IsBIter12 occ E n t0 t1) (h2 : IsBIter12 occ E n t0' t1') :
    t1 ≤ t1' := by
  induction n generalizing t1 t1' with
  | zero => simp only [IsBIter12] at h1 h2; omega
  | succ n ih =>
    rcases h1 with ⟨p1, hp1, hs1⟩
    rcases h2 with ⟨p2, hp2, hs2⟩
    exact bStep12_mono (ih hp1 hp2) hs1 hs2

theorem twelve_k_no_fifth_of_cf_merge (k : Nat) (hk : 3 ≤ k)
    (hmerge : ∃ L_end R_end : Int,
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) (-1) L_end ∧
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) 4 R_end ∧
      R_end ≤ L_end ∧
      -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ L_end)
    (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow (12 * k)) Q) :
    selfBanningRow (12 * k) (Q + 4) ≠ 12 * k + 4 := by
  rcases hmerge with ⟨L_end, R_end, hL, hR, hRleL, hLlo⟩
  let J := (36 * k + 7) * (3 * k)
  let E : Nat := 12 * k + 5
  have hLleR : L_end ≤ R_end := bIter12_mono_local (by omega : (-1 : Int) ≤ 4) hL hR
  have hEq : L_end = R_end := by omega
  rcases bIter12_to_seq hL with ⟨Lseq, hL0, hLJ, hLsteps⟩
  rcases bIter12_to_seq hR with ⟨Rseq, hR0, hRJ, hRsteps⟩
  have hcor : ∀ x : Int, L_end ≤ x → x < 0 → occ4Periodic12 k x = occ4Cf k x :=
    fun x hx1 hx2 => occ4Periodic12_eq_occ4Cf_on_corridor k hk x (by omega) hx2
  have hstepTrans : ∀ {a b : Int}, a ≤ 4 → L_end ≤ b →
      IsBStep12 (occ4Cf k) (E : Int) a b → IsBStep (occ4Periodic12 k) E a b := by
    intro a b ha hb hst
    have hEcast : (E : Int) = 12 * (k : Int) + 5 := by dsimp only [E]; omega
    have haE : a - (E : Int) < 0 := by omega
    have hbneg : b < 0 := by have := hst.2.1; omega
    refine ⟨?_, hst.2.1, ?_⟩
    · rw [hcor b hb hbneg]; exact hst.1
    · intro x hx1 hx2
      rw [hcor x (by omega) (by omega)]
      exact hst.2.2 x hx1 hx2
  have hEcast : (12 * (k : Int) + 5) = (E : Int) := by dsimp only [E]; omega
  have hLper : ∀ j : Nat, j < J → IsBStep (occ4Periodic12 k) E (Lseq j) (Lseq (j + 1)) := by
    intro j hj
    have hle4 : Lseq j ≤ 4 := by
      have := seq_mono_le (by omega) hLsteps (Nat.zero_le j) (by omega); omega
    have hgeEnd : L_end ≤ Lseq (j + 1) := by
      have := seq_mono_le (by omega) hLsteps (by omega : j + 1 ≤ J) (Nat.le_refl J)
      rw [hLJ] at this; exact this
    exact hstepTrans hle4 hgeEnd (by rw [← hEcast]; exact hLsteps j hj)
  have hRper : ∀ j : Nat, j < J → IsBStep (occ4Periodic12 k) E (Rseq j) (Rseq (j + 1)) := by
    intro j hj
    have hle4 : Rseq j ≤ 4 := by
      have := seq_mono_le (by omega) hRsteps (Nat.zero_le j) (by omega); omega
    have hgeEnd : L_end ≤ Rseq (j + 1) := by
      have := seq_mono_le (by omega) hRsteps (by omega : j + 1 ≤ J) (Nat.le_refl J)
      rw [hRJ, ← hEq] at this; exact this
    exact hstepTrans hle4 hgeEnd (by rw [← hEcast]; exact hRsteps j hj)
  -- Check `-1` is open under `occ4Periodic12 k`
  have hm1open : occ4Periodic12 k (-1) = false := by
    have hlo : -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ -1 := by
      have h1 : (30 * (k : Int) - 1) ≥ 1 := by omega
      have h2 : (4 * (k : Int) + 1) ≥ 1 := by omega
      have h3 : (12 * (k : Int) + 1) ≥ 1 := by omega
      have hp1 : 1 ≤ (30 * (k : Int) - 1) * (4 * (k : Int) + 1) := by
        have := Int.mul_le_mul h1 h2 (by omega) (by omega); simpa using this
      have h123 : 1 ≤ (30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) := by
        have := Int.mul_le_mul hp1 h3 (by omega) (by omega); simpa using this
      rw [Int.neg_mul, Int.neg_mul]; omega
    rw [occ4Periodic12_eq_occ4Cf_on_corridor k hk (-1) hlo (by omega)]
    have hdm := ediv_emod_of_eq (by omega : (0 : Int) < 12 * (k : Int) + 1)
      (by omega : 0 ≤ 12 * (k : Int)) (by omega : 12 * (k : Int) < 12 * (k : Int) + 1)
      (show (-1 : Int) = (12 * (k : Int) + 1) * (-1) + 12 * (k : Int) by
        rw [Int.mul_neg, Int.mul_one]; omega)
    have hqm : (-1 : Int) % (12 * (k : Int) + 1) = 12 * (k : Int) := hdm.2
    have hqh : (-1 : Int) % (6 * (k : Int) + 1) = 6 * (k : Int) :=
      (ediv_emod_of_eq (by omega) (by omega) (by omega)
        (show (-1 : Int) = (6 * (k : Int) + 1) * (-1) + 6 * (k : Int) by
          rw [Int.mul_neg, Int.mul_one]; omega)).2
    have hqc : (-1 : Int) % (4 * (k : Int) + 1) = 4 * (k : Int) :=
      (ediv_emod_of_eq (by omega) (by omega) (by omega)
        (show (-1 : Int) = (4 * (k : Int) + 1) * (-1) + 4 * (k : Int) by
          rw [Int.mul_neg, Int.mul_one]; omega)).2
    exact occ4Cf_eq_false_of_ne hdm.1 hdm.2 (by omega) (by rw [hqm]; omega)
      (fun h => by rw [hqh] at h; omega) (fun h => by rw [hqc] at h; omega)
  exact no_recurrence_of_bchain_merge_upto
    (n := 12 * k) (v := 12 * k + 4) (P := P4_12 k) (r := 4) (J := J) (rprev := -1)
    (occ := occ4Periodic12 k) (Lseq := Lseq) (Rseq := Rseq)
    (by omega) (P4_12_pos k) (occ4Periodic12_periodic k) (occ4Periodic12_match k (by omega))
    hm1open (by omega) hL0 hR0 hLper hRper (by rw [hLJ, hRJ, hEq]) hQ

end SelfBanningRowsOpeningRunDeparture
