/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs
public import SelfBanningRowsOpeningRunDeparture.Periodicity
public import SelfBanningRowsOpeningRunDeparture.SmallResidues
public import SelfBanningRowsOpeningRunDeparture.FourthSymbol
public import SelfBanningRowsOpeningRunDeparture.TwelveKBase

/-!
# Finite Cases and Small-`k` Pure-Kernel Certificates (`FiniteCases`)

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`) proofs of `twelve_k_merge_345`
(`k ∈ {3, 4, 5}`), `twentyfour_no_fifth_at_aligned` (`n = 24`), `twelve_fifth_at_aligned`,
and `twelve_no_sixth_at_aligned` (`n = 12`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### 1. Logarithmic-depth pure-kernel backward stepper -/

private def bSearch (occ : Int → Bool) (x : Int) : Nat → Option Int
  | 0 => none | fuel + 1 => if occ x then bSearch occ (x - 1) fuel else some x

private def bIter2 (occ : Int → Bool) (E : Int) (fuel : Nat) : Nat → Int → Option Int
  | 0, t => bSearch occ (t - E) fuel
  | k + 1, t => (bIter2 occ E fuel k t).bind (bIter2 occ E fuel k)

private def bIterPows (occ : Int → Bool) (E : Int) (fuel : Nat) : List Nat → Int → Option Int
  | [], t => some t
  | k :: ks, t => (bIter2 occ E fuel k t).bind (bIterPows occ E fuel ks)

private theorem bSearch_sound {occ : Int → Bool} {x b : Int} {fuel : Nat}
    (h : bSearch occ x fuel = some b) :
    occ b = false ∧ b ≤ x ∧ ∀ y : Int, b < y → y ≤ x → occ y = true := by
  induction fuel generalizing x with
  | zero => cases h
  | succ fuel ih =>
    unfold bSearch at h
    cases hx : occ x with
    | false => simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨hx, Int.le_refl x, fun _ _ _ => by omega⟩
    | true =>
      simp only [hx, ↓reduceIte] at h; obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨h1, by omega, fun y hy1 hy2 => if hyx : y = x then hyx ▸ hx else h3 y hy1 (by omega)⟩

private theorem bIter2_sound {occ : Int → Bool} {E t0 tend : Int} {fuel k : Nat}
    (h : bIter2 occ E fuel k t0 = some tend) : IsBIter12 occ E (2 ^ k) t0 tend := by
  induction k generalizing t0 tend with
  | zero => exact ⟨t0, rfl, bSearch_sound h⟩
  | succ k ih =>
    unfold bIter2 at h; cases h1 : bIter2 occ E fuel k t0 with
    | none => simp [h1] at h
    | some mid =>
      simp only [h1, Option.bind_some] at h
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega]
      exact bIter12_add (ih h1) (ih h)

private theorem bIterPows_sound {occ : Int → Bool} {E t0 tend : Int} {fuel : Nat} {ks : List Nat}
    (h : bIterPows occ E fuel ks t0 = some tend) : IsBIter12 occ E (ks.map (2 ^ ·)).sum t0 tend := by
  induction ks generalizing t0 with
  | nil => simp only [bIterPows, Option.some.injEq] at h; exact h.symm
  | cons k ks ih =>
    unfold bIterPows at h; cases h1 : bIter2 occ E fuel k t0 with
    | none => simp [h1] at h
    | some mid =>
      simp only [h1, Option.bind_some] at h
      simpa [List.map_cons, List.sum_cons] using bIter12_add (bIter2_sound h1) (ih h)

private theorem exists_bchain_of_bIter12 {occ : Int → Bool} {E J : Nat} {t0 tend : Int}
    (h : IsBIter12 occ (E : Int) J t0 tend) :
    ∃ seq : Nat → Int, seq 0 = t0 ∧ seq J = tend ∧ ∀ j < J, IsBStep occ E (seq j) (seq (j + 1)) := by
  induction J generalizing tend with
  | zero => exact ⟨fun _ => t0, rfl, h.symm, fun _ hj => by omega⟩
  | succ J ih =>
    rcases h with ⟨tprev, hprev, hstep⟩; obtain ⟨seq, h0, hJ, hsteps⟩ := ih hprev
    refine ⟨fun j => if j = J + 1 then tend else seq j, by simp [h0], by simp, fun j hj => ?_⟩
    by_cases hjJ : j = J
    · subst hjJ; simp only [Nat.ne_of_lt (Nat.lt_succ_self j), ↓reduceIte, hJ]; exact hstep
    · simp only [show j ≠ J + 1 by omega, show j + 1 ≠ J + 1 by omega, ↓reduceIte]; exact hsteps j (by omega)

/-! ### 2. Concrete `k = 3, 4, 5` (`n = 36, 48, 60`) merger on `occ4Cf` -/

private theorem merge_k3_L : bIterPows (occ4Cf 3) 41 6 [10, 3, 1, 0] (-1) = some (-42551) := by decide
private theorem merge_k3_R : bIterPows (occ4Cf 3) 41 6 [10, 3, 1, 0] 4 = some (-42551) := by decide
private theorem merge_k4_L : bIterPows (occ4Cf 4) 53 6 [10, 9, 8, 4, 2] (-1) = some (-96188) := by decide
private theorem merge_k4_R : bIterPows (occ4Cf 4) 53 6 [10, 9, 8, 4, 2] 4 = some (-96188) := by decide
private theorem merge_k5_L : bIterPows (occ4Cf 5) 65 6 [11, 9, 7, 6, 5, 4, 2, 0] (-1) = some (-182513) := by decide
private theorem merge_k5_R : bIterPows (occ4Cf 5) 65 6 [11, 9, 7, 6, 5, 4, 2, 0] 4 = some (-182513) := by decide

/-- Concrete backward-frontier merger for `n = 12 * k` at `k ∈ {3, 4, 5}` (`n = 36, 48, 60`). -/
theorem twelve_k_merge_345 (k : Nat) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    ∃ L_end R_end : Int,
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) (-1) L_end ∧
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) 4 R_end ∧
      R_end ≤ L_end ∧
      -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ L_end := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨-42551, -42551, bIterPows_sound merge_k3_L, bIterPows_sound merge_k3_R, Int.le_refl _, by decide⟩
  · exact ⟨-96188, -96188, bIterPows_sound merge_k4_L, bIterPows_sound merge_k4_R, Int.le_refl _, by decide⟩
  · exact ⟨-182513, -182513, bIterPows_sound merge_k5_L, bIterPows_sound merge_k5_R, Int.le_refl _, by decide⟩

/-! ### 3. Fast bitmask-backed 4-symbol oracle for `n = 6 * k` -/

private theorem lower3_of_sixk (k : Nat) (hk : 1 ≤ k) :
    (∀ t, selfBanningRow (6 * k) t = 6 * k ↔ (6 * k + 1) ∣ t) ∧
    (∀ t, selfBanningRow (6 * k) t = 6 * k + 1 ↔ occ2 k (t / (6 * k + 1)) (t % (6 * k + 1))) ∧
    (∀ t, selfBanningRow (6 * k) t = 6 * k + 2 ↔ occ3 k (t / (6 * k + 1)) (t % (6 * k + 1))) := by
  refine ⟨first_symbol_iff (6 * k) (by omega), second_symbol_iff (6 * k) (by omega), fun t => ?_⟩
  have h6 : 2 * (3 * k) = 6 * k := by omega
  simpa only [h6, isThirdPos, occ3] using third_symbol_iff (3 * k) (by omega) t

private def preFromMask (mask g : Nat) : Nat := if Nat.testBit mask g then 2 else 1

private def checkPreMask2 (k a b mask : Nat) : Bool :=
  (preFromMask mask 0 == 1) &&
  allRange a (fun i => allRange b (fun j =>
    preFromMask mask (i * b + j + 1) == groupCarry k (i * b + j) (preFromMask mask (i * b + j))))

private theorem preFromMask_eq_schedPre {k a b mask : Nat} (hb : 0 < b)
    (hchk : checkPreMask2 k a b mask = true) : ∀ g < a * b + 1, preFromMask mask g = schedPre k g := by
  simp only [checkPreMask2, Bool.and_eq_true, beq_iff_eq, allRange_eq_true_iff] at hchk
  intro g hg; induction g with
  | zero => exact hchk.1
  | succ g ih =>
    have hdm : g / b * b + g % b = g := by have := Nat.div_add_mod g b; rw [Nat.mul_comm] at this; exact this
    have hs := hchk.2 (g / b) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b a]; omega)) (g % b) (Nat.mod_lt g hb)
    rw [hdm] at hs; rw [hs, ih (by omega)]; rfl

private def occ4Fast (k mask : Nat) (x : Int) : Bool :=
  let m := 6 * k + 1; let c1 := 2 * k + 1
  let t := (x % ((m * (m * (3 * k + 1)) * c1 : Nat) : Int)).toNat
  let q := t / m; let r := t % m
  (r == 0) || occ2B k q r || occ3B k q r ||
    (decide (q % c1 < 2 * k) && (r == 3 * (q % c1) + groupOffsetAux k ((q / c1) * c1) (preFromMask mask (q / c1)) (q % c1)))

private theorem occ4Fast_periodic (k mask : Nat) (x : Int) :
    occ4Fast k mask (x + (((6 * k + 1) * ((6 * k + 1) * (3 * k + 1)) * (2 * k + 1) : Nat) : Int)) = occ4Fast k mask x := by
  simp only [occ4Fast, Int.add_emod_right]

private theorem occ4Fast_match (k a b mask : Nat) (hk : 1 ≤ k) (hb : 0 < b)
    (hab : a * b + 1 = (6 * k + 1) * (3 * k + 1)) (hchk : checkPreMask2 k a b mask = true) (t : Nat) :
    occ4Fast k mask (t : Int) = true ↔ selfBanningRow (6 * k) t < 6 * k + 4 := by
  let P4 := (6 * k + 1) * ((6 * k + 1) * (3 * k + 1)) * (2 * k + 1)
  have hP4_pos : 0 < P4 := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (by omega)
  obtain ⟨hl1, hl2, hl3⟩ := lower3_of_sixk k hk
  have h4 := fourth_symbol_iff_of_lower k hk hl1 hl2 hl3
  have hper4 : ∀ u, rowProj (6 * k) 4 (u + P4) = rowProj (6 * k) 4 u := fun u => by
    rw [show P4 = (6 * k + 1) ^ 2 * (3 * k + 1) * (2 * k + 1) by dsimp only [P4]; rw [Nat.pow_two]; ac_rfl]
    exact rowProj_four_periodic_of_lower k hk hl1 hl2 hl3 u
  have hproj_eq : rowProj (6 * k) 4 t = rowProj (6 * k) 4 (t % P4) := by
    conv => lhs; rw [show t = t % P4 + (t / P4) * P4 by have := Nat.div_add_mod t P4; rw [Nat.mul_comm] at this; omega]
    exact purePeriod_add_mul hper4 (t % P4) (t / P4)
  have hnz : ∀ u, selfBanningRow (6 * k) u < 6 * k + 4 ↔ rowProj (6 * k) 4 u ≠ 0 := fun u => by
    have := selfBanningRow_ge (6 * k) u; unfold rowProj; split <;> omega
  rw [hnz t, hproj_eq, ← hnz (t % P4)]
  have hs_lt : t % P4 < P4 := Nat.mod_lt t hP4_pos
  have hq_lt : t % P4 / (6 * k + 1) < (6 * k + 1) * (3 * k + 1) * (2 * k + 1) :=
    Nat.div_lt_of_lt_mul (show t % P4 < (6 * k + 1) * ((6 * k + 1) * (3 * k + 1) * (2 * k + 1)) by
      have : P4 = (6 * k + 1) * ((6 * k + 1) * (3 * k + 1) * (2 * k + 1)) := by dsimp only [P4]; ac_rfl
      omega)
  have hpre := preFromMask_eq_schedPre hb hchk (t % P4 / (6 * k + 1) / (2 * k + 1))
    (by rw [hab]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 * k + 1)]; exact hq_lt))
  have hocc_iff : occ4Fast k mask (t : Int) = true ↔
      (6 * k + 1) ∣ (t % P4) ∨ occ2 k (t % P4 / (6 * k + 1)) (t % P4 % (6 * k + 1)) ∨
      occ3 k (t % P4 / (6 * k + 1)) (t % P4 % (6 * k + 1)) ∨ isFourthPos k (t % P4) := by
    unfold occ4Fast; dsimp only
    rw [show ((t : Int) % (P4 : Int)).toNat = t % P4 by rw [← Int.natCast_emod, Int.toNat_natCast], hpre]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      occ2B_eq_true_iff, occ3B_eq_true_iff, Nat.dvd_iff_mod_eq_zero, isFourthPos, schedOff, or_assoc]
  rw [hocc_iff, ← hl1 (t % P4), ← hl2 (t % P4), ← hl3 (t % P4), ← h4 (t % P4)]
  have := selfBanningRow_ge (6 * k) (t % P4); omega

/-! ### 4. `n = 24` (`k = 4`) fifth-symbol extinction -/

private def mask24 : Nat := 0x9240026d810000000000490049b00480000000002409360016c0000000001124c000db6
private theorem checkPre24 : checkPreMask2 4 18 18 mask24 = true := by decide
private theorem occ24_neg1 : occ4Fast 4 mask24 (-1) = false := by decide
private theorem merge24_L : bIterPows (occ4Fast 4 mask24) 29 6 [8, 7, 6, 4, 2] (-1) = some (-13651) := by decide
private theorem merge24_R : bIterPows (occ4Fast 4 mask24) 29 6 [8, 7, 6, 4, 2] 4 = some (-13651) := by decide

/-- Fifth-symbol extinction at `n = 24`: `a_24(Q + 4) ≠ 28` for every aligned multiple `Q`. -/
theorem twentyfour_no_fifth_at_aligned (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow 24) Q) : selfBanningRow 24 (Q + 4) ≠ 28 := by
  obtain ⟨Lseq, hL0, hLJ, hLstep⟩ := exists_bchain_of_bIter12 (E := 29) (bIterPows_sound merge24_L)
  obtain ⟨Rseq, hR0, hRJ, hRstep⟩ := exists_bchain_of_bIter12 (E := 29) (bIterPows_sound merge24_R)
  exact no_recurrence_of_bchain_merge_upto (n := 24) (v := 28) (P := 73125) (r := 4) (J := 468)
    (rprev := -1) (occ := occ4Fast 4 mask24) (Lseq := Lseq) (Rseq := Rseq)
    (by omega) (by decide) (occ4Fast_periodic 4 mask24)
    (occ4Fast_match 4 18 18 mask24 (by omega) (by omega) rfl checkPre24)
    occ24_neg1 (by omega) hL0 hR0 hLstep hRstep (hLJ.trans hRJ.symm) hQ

/-! ### 5. `n = 12` (`k = 2`) fifth-symbol recurrence and sixth-symbol extinction -/

private def mask12 : Nat := 0x9026040000044c036
private theorem checkPre12 : checkPreMask2 2 9 10 mask12 = true := by decide

private def mask16Word : Nat → Nat
  | 0  => 0x1000080002000100004000200010000800040001000080004000200010000800020000800020000800040002000100008000400020001000080004000200010
  | 1  => 0x8000400020000800040002000100008000400020001000040001000080004000200004000100008000400010000800040002000080004000200010000800
  | 2  => 0x400020001000080004000080004000200010000800040001000080004000080004000200008000400020000800040002000100008000400010000800040001
  | 3  => 0x80004000080004000200010000800040002000100008000200010000800020000400020000800040002000100008000400020000800040002000100004000080
  | 4  => 0x800008000400020001000080004000200008000400020001000080004000080002000100008000200010000800040001000080004000200010000400010000
  | 5  => 0x40000800040002000080002000100004000200010000800040002000100008000400020000800010000400020001000020001000040002000080004000100
  | 6  => 0x2000080004000200010000400010000800040001000080004000200008000400020000400020001000080004000200004000200010000800040002000100008
  | 7  => 0x4000200010000400020001000040002000100008000400020000800040002000080004000200010000800040000400020001000080004000200010000400
  | 8  => 0x800040002000100008000400020001000040002000080004000100008000400010000200010000400020001000080004000200010000400020001000080004
  | 9  => 0x40002000100008000200010000800040002000100008000200010000800040002000040002000080004000100004000200010000800040002000100008000200
  | 10 => 0x200010000800040002000100004000200010000800040002000100004000200004000200010000800010000800040002000080004000200008000400020000
  | 11 => 0x4000200010000400020001000080002000100004000200010000800040002000040
  | _  => 0

private def isUse16 (r : Nat) : Bool := Nat.testBit (mask16Word (r / 512)) (r % 512)

private def check16Init : Bool :=
  allRange 16 (fun t => isUse16 t == (!occ4Fast 2 mask12 (t : Int) && allRange t (fun j => !isUse16 (t - 1 - j))))

private def check16Row (a : Nat) : Bool :=
  allRange 91 (fun b =>
    let r := a * 91 + b
    if anyRange 16 (fun j => isUse16 ((r + 5915 - 1 - j) % 5915)) then !isUse16 r
    else isUse16 r == !occ4Fast 2 mask12 (r : Int))

private def check16Chunk (lo len : Nat) : Bool :=
  allRange len (fun d => check16Row (lo + d))

private theorem check16Init_ok : check16Init = true := by decide
private theorem check16Chunk_0 : check16Chunk 0 5 = true := by decide
private theorem check16Chunk_1 : check16Chunk 5 5 = true := by decide
private theorem check16Chunk_2 : check16Chunk 10 5 = true := by decide
private theorem check16Chunk_3 : check16Chunk 15 5 = true := by decide
private theorem check16Chunk_4 : check16Chunk 20 5 = true := by decide
private theorem check16Chunk_5 : check16Chunk 25 5 = true := by decide
private theorem check16Chunk_6 : check16Chunk 30 5 = true := by decide
private theorem check16Chunk_7 : check16Chunk 35 5 = true := by decide
private theorem check16Chunk_8 : check16Chunk 40 5 = true := by decide
private theorem check16Chunk_9 : check16Chunk 45 5 = true := by decide
private theorem check16Chunk_10 : check16Chunk 50 5 = true := by decide
private theorem check16Chunk_11 : check16Chunk 55 5 = true := by decide
private theorem check16Chunk_12 : check16Chunk 60 5 = true := by decide

private theorem check16Row_of_chunk {lo len a : Nat} (h : check16Chunk lo len = true)
    (h1 : lo ≤ a) (h2 : a < lo + len) : check16Row a = true := by
  have hmem := (allRange_eq_true_iff len _).1 h (a - lo) (by omega)
  rwa [show lo + (a - lo) = a by omega] at hmem

private theorem check16Row_ok (a : Nat) (ha : a < 65) : check16Row a = true := by
  if h0 : a < 5 then exact check16Row_of_chunk check16Chunk_0 (by omega) (by omega)
  else if h1 : a < 10 then exact check16Row_of_chunk check16Chunk_1 (by omega) (by omega)
  else if h2 : a < 15 then exact check16Row_of_chunk check16Chunk_2 (by omega) (by omega)
  else if h3 : a < 20 then exact check16Row_of_chunk check16Chunk_3 (by omega) (by omega)
  else if h4 : a < 25 then exact check16Row_of_chunk check16Chunk_4 (by omega) (by omega)
  else if h5 : a < 30 then exact check16Row_of_chunk check16Chunk_5 (by omega) (by omega)
  else if h6 : a < 35 then exact check16Row_of_chunk check16Chunk_6 (by omega) (by omega)
  else if h7 : a < 40 then exact check16Row_of_chunk check16Chunk_7 (by omega) (by omega)
  else if h8 : a < 45 then exact check16Row_of_chunk check16Chunk_8 (by omega) (by omega)
  else if h9 : a < 50 then exact check16Row_of_chunk check16Chunk_9 (by omega) (by omega)
  else if h10 : a < 55 then exact check16Row_of_chunk check16Chunk_10 (by omega) (by omega)
  else if h11 : a < 60 then exact check16Row_of_chunk check16Chunk_11 (by omega) (by omega)
  else exact check16Row_of_chunk check16Chunk_12 (by omega) (by omega)

private theorem twelve_sym16_iff (t : Nat) : selfBanningRow 12 t = 16 ↔ isUse16 (t % 5915) = true := by
  have hchk1 : ∀ t < 16, (isUse16 t == (!occ4Fast 2 mask12 (t : Int) && allRange t (fun j => !isUse16 (t - 1 - j)))) = true :=
    (allRange_eq_true_iff 16 _).1 check16Init_ok
  have hchk2 : ∀ a < 65, ∀ b < 91,
      (let r := a * 91 + b
       if anyRange 16 (fun j => isUse16 ((r + 5915 - 1 - j) % 5915)) then !isUse16 r
       else isUse16 r == !occ4Fast 2 mask12 (r : Int)) = true := fun a ha =>
    (allRange_eq_true_iff 91 _).1 (check16Row_ok a ha)
  refine Nat.strongRecOn (motive := fun t => selfBanningRow 12 t = 16 ↔ isUse16 (t % 5915) = true) t fun t ih => ?_
  have hocc : occ4Fast 2 mask12 (t : Int) = true ↔ selfBanningRow 12 t < 16 :=
    occ4Fast_match 2 9 10 mask12 (by omega) (by omega) rfl checkPre12 t
  have heq16 : selfBanningRow 12 t = 16 ↔ ¬ selfBanningRow 12 t < 16 ∧ ¬ IsBanned (selfBanningRow 12) t 16 := by
    have ⟨hge, hnb, hlt⟩ := selfBanningRow_spec 12 t
    refine ⟨fun h => ⟨by omega, h ▸ hnb⟩, fun ⟨h1, h2⟩ => ?_⟩
    if hgt : 16 < selfBanningRow 12 t then exact False.elim (h2 (hlt 16 (by omega) hgt)) else omega
  have hban : IsBanned (selfBanningRow 12) t 16 ↔ ∃ j < min t 16, isUse16 ((t - 1 - j) % 5915) = true :=
    ⟨fun ⟨s, hst, hdist, hs⟩ => ⟨t - 1 - s, by omega, by rw [show t - 1 - (t - 1 - s) = s by omega]; exact (ih s hst).1 hs⟩,
     fun ⟨j, hj, hu⟩ => ⟨t - 1 - j, by omega, by omega, (ih (t - 1 - j) (by omega)).2 hu⟩⟩
  rw [heq16, ← hocc, hban]
  by_cases ht16 : t < 16
  · have hrow := hchk1 t ht16; simp only [beq_iff_eq] at hrow
    rw [Nat.mod_eq_of_lt (by omega), hrow, Bool.and_eq_true, Bool.not_eq_true', allRange_eq_true_iff]
    refine ⟨fun ⟨h1, h2⟩ => ⟨by cases h : occ4Fast 2 mask12 (t : Int) <;> simp_all, fun j hj => ?_⟩,
      fun ⟨h1, h2⟩ => ⟨by simp [h1], fun ⟨j, hj, hu⟩ => by have h3 := h2 j (by omega); rw [Nat.mod_eq_of_lt (by omega)] at hu; simp [hu] at h3⟩⟩
    simp only [Bool.not_eq_true']; cases h : isUse16 (t - 1 - j)
    · rfl
    · exact False.elim (h2 ⟨j, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; exact h⟩)
  · have hsub : ∀ j < 16, (t - 1 - j) % 5915 = (t % 5915 + 5915 - 1 - j) % 5915 := fun j hj => by
      have hdm := Nat.div_add_mod t 5915; have hrlt := Nat.mod_lt t (by decide : 0 < 5915)
      by_cases hjr : j + 1 ≤ t % 5915
      · rw [show t - 1 - j = (t % 5915 - 1 - j) + (t / 5915) * 5915 by omega, Nat.add_mul_mod_self_right,
          show t % 5915 + 5915 - 1 - j = (t % 5915 - 1 - j) + 1 * 5915 by omega, Nat.add_mul_mod_self_right]
      · have hq : 1 ≤ t / 5915 := by cases h : t / 5915 <;> simp_all <;> omega
        have hmul : (t / 5915 - 1) * 5915 + 5915 = 5915 * (t / 5915) := by
          rw [show (t / 5915 - 1) * 5915 + 5915 = ((t / 5915 - 1) + 1) * 5915 by rw [Nat.add_mul, Nat.one_mul],
            Nat.sub_add_cancel hq, Nat.mul_comm]
        rw [show t - 1 - j = (t % 5915 + 5915 - 1 - j) + (t / 5915 - 1) * 5915 by omega, Nat.add_mul_mod_self_right]
    have hocc_mod : occ4Fast 2 mask12 (t : Int) = occ4Fast 2 mask12 ((t % 5915 : Nat) : Int) := by
      unfold occ4Fast; dsimp only
      have h1 : ((t : Int) % ((5915 : Nat) : Int)).toNat = t % 5915 := by rw [← Int.natCast_emod, Int.toNat_natCast]
      have h2 : (((t % 5915 : Nat) : Int) % ((5915 : Nat) : Int)).toNat = t % 5915 := by
        rw [← Int.natCast_emod, Nat.mod_mod, Int.toNat_natCast]
      change _ = _; simp only [show 6 * 2 + 1 = 13 from rfl, show 2 * 2 + 1 = 5 from rfl,
        show 13 * (13 * (3 * 2 + 1)) * 5 = 5915 from rfl] at *; rw [h1, h2]
    have hdm : t % 5915 / 91 * 91 + t % 5915 % 91 = t % 5915 := by have := Nat.div_add_mod (t % 5915) 91; omega
    have hrow := hchk2 (t % 5915 / 91) (Nat.div_lt_of_lt_mul (by have := Nat.mod_lt t (by decide : 0 < 5915); omega))
      (t % 5915 % 91) (Nat.mod_lt _ (by decide))
    rw [hdm] at hrow
    cases hb : anyRange 16 (fun j => isUse16 ((t % 5915 + 5915 - 1 - j) % 5915)) with
    | true =>
      simp only [hb, ↓reduceIte, Bool.not_eq_true'] at hrow
      obtain ⟨j, hj, hu⟩ := (anyRange_eq_true_iff 16 _).1 hb
      rw [hrow]; exact ⟨fun ⟨_, hnb⟩ => False.elim (hnb ⟨j, by omega, by rw [hsub j hj]; exact hu⟩), fun h => by cases h⟩
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hrow
      have hnb : ¬ ∃ j < min t 16, isUse16 ((t - 1 - j) % 5915) = true := by
        rintro ⟨j, hj, hu⟩
        have ht : anyRange 16 (fun j => isUse16 ((t % 5915 + 5915 - 1 - j) % 5915)) = true :=
          (anyRange_eq_true_iff 16 _).2 ⟨j, by omega, by rw [← hsub j (by omega)]; exact hu⟩
        rw [hb] at ht; cases ht
      rw [hocc_mod, hrow]; cases occ4Fast 2 mask12 ((t % 5915 : Nat) : Int) <;> simp [hnb]

/-- Fifth-symbol recurrence at `n = 12`: `a_12(Q + 4) = 16` for every aligned multiple `Q`. -/
theorem twelve_fifth_at_aligned (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow 12) Q) : selfBanningRow 12 (Q + 4) = 16 := by
  have hpure5 : ∀ t, rowProj 12 5 (t + 5915) = rowProj 12 5 t := fun t => by
    obtain ⟨hl1, hl2, hl3⟩ := lower3_of_sixk 2 (by omega)
    have h4 : rowProj 12 4 (t + 5915) = rowProj 12 4 t := by
      simpa using rowProj_four_periodic_of_lower 2 (by omega) hl1 hl2 hl3 t
    have h16 : selfBanningRow 12 (t + 5915) = 16 ↔ selfBanningRow 12 t = 16 := by
      rw [twelve_sym16_iff, twelve_sym16_iff, Nat.add_mod_right]
    have := selfBanningRow_ge 12 t; have := selfBanningRow_ge 12 (t + 5915)
    unfold rowProj at h4 ⊢
    by_cases hlt1 : selfBanningRow 12 t < 16
    · have hlt2 : selfBanningRow 12 (t + 5915) < 16 := by split at h4; assumption; omega
      simp only [hlt1, hlt2, ↓reduceIte] at h4; simp [show selfBanningRow 12 t < 17 by omega, h4]
    · have hlt2 : ¬ selfBanningRow 12 (t + 5915) < 16 := fun h2 => by simp [hlt1, h2] at h4; omega
      by_cases heq1 : selfBanningRow 12 t = 16
      · simp [heq1, h16.2 heq1]
      · have := fun h => heq1 (h16.1 h)
        simp [show ¬ selfBanningRow 12 t < 17 by omega, show ¬ selfBanningRow 12 (t + 5915) < 17 by omega]
  rw [aligned_eq_of_pure_proj_lt (n := 12) (K := 5) (P := 5915) (t := 4) (by decide) hpure5 hQ
      (by rw [opening_run 12 4 (by omega)]; omega), opening_run 12 4 (by omega)]

private def occ5_12 (x : Int) : Bool := occ4Fast 2 mask12 x || isUse16 (x % 5915).toNat
private theorem occ12_neg1 : occ5_12 (-1) = false := by decide
private theorem merge12_L : bIterPows occ5_12 18 6 [2, 0] (-1) = some (-92) := by decide
private theorem merge12_R : bIterPows occ5_12 18 6 [2, 0] 5 = some (-92) := by decide

/-- Sixth-symbol extinction at `n = 12`: `a_12(Q + 5) ≠ 17` for every aligned multiple `Q`. -/
theorem twelve_no_sixth_at_aligned (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow 12) Q) : selfBanningRow 12 (Q + 5) ≠ 17 := by
  have hper : ∀ x : Int, occ5_12 (x + 5915) = occ5_12 x := fun x => by
    unfold occ5_12; have h4 : occ4Fast 2 mask12 (x + 5915) = occ4Fast 2 mask12 x := occ4Fast_periodic 2 mask12 x
    rw [h4, Int.add_emod_right]
  have hmatch : ∀ t : Nat, occ5_12 (t : Int) = true ↔ selfBanningRow 12 t < 17 := fun t => by
    unfold occ5_12
    have h4 : occ4Fast 2 mask12 (t : Int) = true ↔ selfBanningRow 12 t < 16 :=
      occ4Fast_match 2 9 10 mask12 (by omega) (by omega) rfl checkPre12 t
    have htoNat : ((t : Int) % ((5915 : Nat) : Int)).toNat = t % 5915 := by rw [← Int.natCast_emod, Int.toNat_natCast]
    rw [Bool.or_eq_true, h4]
    change selfBanningRow 12 t < 16 ∨ isUse16 ((t : Int) % ((5915 : Nat) : Int)).toNat = true ↔ _
    rw [htoNat, ← twelve_sym16_iff t]; omega
  obtain ⟨Lseq, hL0, hLJ, hLstep⟩ := exists_bchain_of_bIter12 (E := 18) (bIterPows_sound merge12_L)
  obtain ⟨Rseq, hR0, hRJ, hRstep⟩ := exists_bchain_of_bIter12 (E := 18) (bIterPows_sound merge12_R)
  exact no_recurrence_of_bchain_merge_upto (n := 12) (v := 17) (P := 5915) (r := 5) (J := 5)
    (rprev := -1) (occ := occ5_12) (Lseq := Lseq) (Rseq := Rseq)
    (by omega) (by decide) hper hmatch occ12_neg1 (by omega) hL0 hR0 hLstep hRstep (hLJ.trans hRJ.symm) hQ

end SelfBanningRowsOpeningRunDeparture
