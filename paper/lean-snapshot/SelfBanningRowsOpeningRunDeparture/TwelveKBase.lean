/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs

/-!
# Closed-Form 12k Corridor Walker & Algebraic Elimination Engine (`TwelveKBase`)

Provides the exact `Int`-coordinate 4-symbol occupancy oracle `occ4Cf` (using the 16-regime
closed-form fourth-symbol negative corridor `fourthCorridorVInt`), the exact quadratic-to-linear
mod/div identities for `Q_g = -(4*t + r) * (3*k + 1)`, the 0/1/2-hit group-transfer lemmas
`group_walk_0`, `group_walk_1`, `group_walk_2`, and the upper envelope bound `upper_envelope_step`.

Zero `sorry`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-- Exact 16-regime closed-form fourth-symbol offset `v ∈ {1, 2, 3}` for negative row
`q = -s * (4 * k + 1) + i` with `1 ≤ s ≤ 30 * k`, `0 ≤ i < 4 * k`, and `k ≥ 3`. -/
def fourthCorridorVInt (k : Nat) (s i : Int) : Int :=
  let p := s / 3
  let rho := s % 3
  let K : Int := (k : Int)
  if rho = 0 then
    if p ≤ 4 * K + 1 then 1
    else if p ≤ 6 * K then if 12 * K + 3 - 2 * p ≤ i then 2 else 1
    else if p ≤ 8 * K + 1 then 2
    else if 12 * K + 1 - p ≤ i then 2 else 1
  else if rho = 1 then
    if p = 0 then 1
    else if p ≤ 2 * K then if 4 * K - 2 * p ≤ i then 2 else 1
    else if p ≤ 4 * K then if 4 * K - p ≤ i then 2 else 1
    else if p ≤ 6 * K + 1 then 1
    else if p ≤ 8 * K + 1 then
      if i < 16 * K + 2 - 2 * p then 1
      else if i < 10 * K - p then 2
      else 3
    else 1
  else
    if p ≤ 2 * K then 1
    else if p ≤ 4 * K then if 8 * K - 2 * p ≤ i then 2 else 1
    else if p ≤ 8 * K then if 8 * K - p ≤ i then 2 else 1
    else if p = 8 * K + 1 then 1
    else if 20 * K + 2 - 2 * p ≤ i then 2 else 1

/-- Lower-word symbol label in `{0, 1, 2, 3, 4}` at row `q` and residue `r` (`0 ≤ r < 12*k + 1`)
for `n = 12 * k` (`k ≥ 3`) on the negative corridor `-(30 * k - 1) * (4 * k + 1) ≤ q < 0`. -/
def lowerLabelCf (k : Nat) (q r : Int) : Nat :=
  let m : Int := 12 * (k : Int) + 1
  let h : Int := 6 * (k : Int)
  let h1 : Int := 6 * (k : Int) + 1
  let c : Int := 4 * (k : Int)
  let c1 : Int := 4 * (k : Int) + 1
  if r = 0 then 1
  else if r = 1 + q % m then 2
  else
    let i3 := q % h1
    let b3 := (q / h1) % m
    if i3 < h ∧ r = 1 + 2 * i3 + (if b3 % 2 = 0 ∧ b3 ≤ 2 * i3 then 1 else 0) then 3
    else
      let i4 := q % c1
      let s4 := -(q / c1)
      if i4 < c ∧ r = 3 * i4 + fourthCorridorVInt k s4 i4 then 4
      else 0

/-- Boolean occupancy of the first four symbols `{12k, 12k+1, 12k+2, 12k+3}` at signed time `x`. -/
def occ4Cf (k : Nat) (x : Int) : Bool :=
  let m : Int := 12 * (k : Int) + 1
  lowerLabelCf k (x / m) (x % m) != 0

/-- One backward greedy step predicate: `b` is the largest integer `≤ t - E` with `occ b = false`. -/
def IsBStep12 (occ : Int → Bool) (E : Int) (t b : Int) : Prop :=
  occ b = false ∧ b ≤ t - E ∧ ∀ x : Int, b < x → x ≤ t - E → occ x = true

/-- `j`-fold backward greedy iteration relation: `IsBIter12 occ E j t0 tj`. -/
def IsBIter12 (occ : Int → Bool) (E : Int) : Nat → Int → Int → Prop
  | 0, t0, tj => tj = t0
  | j + 1, t0, tj => ∃ tprev : Int, IsBIter12 occ E j t0 tprev ∧ IsBStep12 occ E tprev tj

/-- Signed time at step `j` of a group starting at row `Q` with current offset `off`. -/
def stepPos12 (k : Nat) (Q : Int) (j : Nat) (off : Int) : Int :=
  (Q - (j : Int)) * (12 * (k : Int) + 1) + (off - 4 * (j : Int))

/-! ### Exact Euclidean division / modulo helper lemmas -/

theorem ediv_emod_of_eq {x d q r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hr1 : r < d)
    (heq : x = d * q + r) : x / d = q ∧ x % d = r := by
  have hdne : d ≠ 0 := by omega
  have h1 : (d * q + r) / d = q + r / d := by
    rw [Int.add_comm, Int.mul_comm d q, Int.add_mul_ediv_right r q hdne]
    omega
  have h2 : r / d = 0 := Int.ediv_eq_zero_of_lt hr0 hr1
  have h3 : (d * q + r) % d = r % d := by
    rw [Int.add_comm, Int.mul_comm d q, Int.add_mul_emod_self_right]
  have h4 : r % d = r := Int.emod_eq_of_lt hr0 hr1
  subst heq
  exact ⟨by rw [h1, h2]; omega, by rw [h3, h4]⟩

theorem emod_add_mul_left (a b d : Int) : (a + d * b) % d = a % d := by
  rw [Int.mul_comm d b, Int.add_mul_emod_self_right]

theorem ediv_add_mul_left {a b d : Int} (hd : d ≠ 0) :
    (a + d * b) / d = a / d + b := by
  rw [Int.mul_comm d b, Int.add_mul_ediv_right a b hd]

/-! ### Quadratic-to-linear mod/div identities for `Q = -(4*t + r) * (3*k + 1)` -/

theorem Q_decomp_m (k : Nat) (t r_grp adj : Int) :
    -(4 * t + r_grp) * (3 * (k : Int) + 1) + adj =
      (-3 * t - r_grp * (3 * (k : Int) + 1) + adj) + (12 * (k : Int) + 1) * (-t) := by
  have h1 : -(4 * t + r_grp) * (3 * (k : Int) + 1) =
      (-4 * t) * (3 * (k : Int) + 1) - r_grp * (3 * (k : Int) + 1) := by
    have : -(4 * t + r_grp) = (-4 * t) - r_grp := by omega
    rw [this, Int.sub_mul]
  have h2 : (-4 * t) * (3 * (k : Int) + 1) = (-12) * ((k : Int) * t) - 4 * t := by
    rw [Int.mul_add, Int.mul_one]
    have hmul : (-4 * t) * (3 * (k : Int)) = (-12) * ((k : Int) * t) := by
      rw [Int.mul_comm (-4) t, Int.mul_assoc, Int.mul_comm (-4) (3 * (k : Int)),
        ← Int.mul_assoc, Int.mul_comm t (3 * (k : Int)), Int.mul_assoc 3 (k : Int) t,
        Int.mul_comm 3 ((k : Int) * t), Int.mul_assoc, Int.mul_comm ((k : Int) * t) (3 * (-4))]
      rfl
    omega
  have h3 : (12 * (k : Int) + 1) * (-t) = (-12) * ((k : Int) * t) - t := by
    rw [Int.add_mul, Int.one_mul]
    have hmul : (12 * (k : Int)) * (-t) = (-12) * ((k : Int) * t) := by
      rw [Int.mul_neg, Int.mul_assoc, Int.neg_mul]
    omega
  omega

theorem Q_decomp_h1 (k : Nat) (t r_grp adj : Int) :
    -(4 * t + r_grp) * (3 * (k : Int) + 1) + adj =
      (-2 * t - r_grp * (3 * (k : Int) + 1) + adj) + (6 * (k : Int) + 1) * (-2 * t) := by
  have h1 := Q_decomp_m k t r_grp adj
  have h2 : (12 * (k : Int) + 1) * (-t) = (6 * (k : Int) + 1) * (-2 * t) + t := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    have hmul : (12 * (k : Int)) * (-t) = (6 * (k : Int)) * (-2 * t) := by
      have ha : (12 * (k : Int)) * (-t) = -(12 * ((k : Int) * t)) := by
        rw [Int.mul_neg, Int.mul_assoc]
      have hb : (6 * (k : Int)) * (-2 * t) = -(12 * ((k : Int) * t)) := by
        have hneg : (-2 : Int) * t = -(2 * t) := by omega
        rw [hneg, Int.mul_neg, ← Int.mul_assoc, Int.mul_assoc 6, Int.mul_comm (k : Int) 2,
          ← Int.mul_assoc 6, Int.mul_assoc (6 * 2)]
        rfl
      rw [ha, hb]
    omega
  omega

theorem Q_decomp_c1 (k : Nat) (t r_grp adj : Int) :
    -(4 * t + r_grp) * (3 * (k : Int) + 1) + adj =
      (-t - r_grp * (3 * (k : Int) + 1) + adj) + (4 * (k : Int) + 1) * (-3 * t) := by
  have h1 := Q_decomp_m k t r_grp adj
  have h2 : (12 * (k : Int) + 1) * (-t) = (4 * (k : Int) + 1) * (-3 * t) + 2 * t := by
    rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    have hmul : (12 * (k : Int)) * (-t) = (4 * (k : Int)) * (-3 * t) := by
      have ha : (12 * (k : Int)) * (-t) = -(12 * ((k : Int) * t)) := by
        rw [Int.mul_neg, Int.mul_assoc]
      have hb : (4 * (k : Int)) * (-3 * t) = -(12 * ((k : Int) * t)) := by
        have hneg : (-3 : Int) * t = -(3 * t) := by omega
        rw [hneg, Int.mul_neg, ← Int.mul_assoc, Int.mul_assoc 4, Int.mul_comm (k : Int) 3,
          ← Int.mul_assoc 4, Int.mul_assoc (4 * 3)]
        rfl
      rw [ha, hb]
    omega
  omega

theorem Q_emod_m (k : Nat) (t r_grp adj : Int) :
    (-(4 * t + r_grp) * (3 * (k : Int) + 1) + adj) % (12 * (k : Int) + 1) =
      (-3 * t - r_grp * (3 * (k : Int) + 1) + adj) % (12 * (k : Int) + 1) := by
  rw [Q_decomp_m, emod_add_mul_left]

theorem Q_ediv_emod_h1 (k : Nat) (t r_grp adj : Int) :
    (-(4 * t + r_grp) * (3 * (k : Int) + 1) + adj) % (6 * (k : Int) + 1) =
      (-2 * t - r_grp * (3 * (k : Int) + 1) + adj) % (6 * (k : Int) + 1) ∧
    (-(4 * t + r_grp) * (3 * (k : Int) + 1) + adj) / (6 * (k : Int) + 1) =
      -2 * t + (-2 * t - r_grp * (3 * (k : Int) + 1) + adj) / (6 * (k : Int) + 1) := by
  have hh1 : (6 * (k : Int) + 1) ≠ 0 := by omega
  rw [Q_decomp_h1, emod_add_mul_left, ediv_add_mul_left hh1]
  exact ⟨rfl, by omega⟩

theorem Q_ediv_emod_c1 (k : Nat) (t r_grp adj : Int) :
    (-(4 * t + r_grp) * (3 * (k : Int) + 1) + adj) % (4 * (k : Int) + 1) =
      (-t - r_grp * (3 * (k : Int) + 1) + adj) % (4 * (k : Int) + 1) ∧
    -((-(4 * t + r_grp) * (3 * (k : Int) + 1) + adj) / (4 * (k : Int) + 1)) =
      3 * t - (-t - r_grp * (3 * (k : Int) + 1) + adj) / (4 * (k : Int) + 1) := by
  have hc1 : (4 * (k : Int) + 1) ≠ 0 := by omega
  rw [Q_decomp_c1, emod_add_mul_left, ediv_add_mul_left hc1]
  exact ⟨rfl, by omega⟩

/-! ### Group-walk composition lemmas (0, 1, or 2 hit events per group) -/

theorem bStep12_unique {occ : Int → Bool} {E t b1 b2 : Int}
    (h1 : IsBStep12 occ E t b1) (h2 : IsBStep12 occ E t b2) : b1 = b2 := by
  rcases Int.lt_trichotomy b1 b2 with hlt | heq | hgt
  · have := h1.2.2 b2 hlt h2.2.1
    rw [h2.1] at this; cases this
  · exact heq
  · have := h2.2.2 b1 hgt h1.2.1
    rw [h1.1] at this; cases this

theorem bStep12_mono {occ : Int → Bool} {E t1 t2 b1 b2 : Int}
    (hle : t1 ≤ t2) (h1 : IsBStep12 occ E t1 b1) (h2 : IsBStep12 occ E t2 b2) : b1 ≤ b2 := by
  by_cases h : b1 ≤ b2
  · exact h
  · have h1le := h1.2.1
    have hgt : b2 < b1 := by omega
    have hle2 : b1 ≤ t2 - E := by omega
    have := h2.2.2 b1 hgt hle2
    rw [h1.1] at this; cases this

theorem bIter12_add {occ : Int → Bool} {E : Int} {j1 j2 : Nat} {t0 t1 t2 : Int}
    (h1 : IsBIter12 occ E j1 t0 t1) (h2 : IsBIter12 occ E j2 t1 t2) :
    IsBIter12 occ E (j1 + j2) t0 t2 := by
  induction j2 generalizing t2 with
  | zero =>
    simp only [IsBIter12] at h2
    subst h2
    exact h1
  | succ j2 ih =>
    rcases h2 with ⟨tprev, hprev, hstep⟩
    exact ⟨tprev, ih hprev, hstep⟩

theorem stepPos12_sub_E (k : Nat) (Q : Int) (j : Nat) (off : Int) :
    stepPos12 k Q j off - (12 * (k : Int) + 5) = stepPos12 k Q (j + 1) off := by
  unfold stepPos12
  have hsucc : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  rw [hsucc]
  have h1 : (Q - ((j : Int) + 1)) * (12 * (k : Int) + 1) =
      (Q - (j : Int)) * (12 * (k : Int) + 1) - (12 * (k : Int) + 1) := by
    have : Q - ((j : Int) + 1) = (Q - (j : Int)) - 1 := by omega
    rw [this, Int.sub_mul, Int.one_mul]
  omega

theorem stepPos12_end (k : Nat) (Q : Int) (off : Int) :
    stepPos12 k Q (3 * k) off = (Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + (off + 1) := by
  unfold stepPos12
  have h3k : ((3 * k : Nat) : Int) = 3 * (k : Int) := by omega
  rw [h3k]
  have h1 : (Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) =
      (Q - 3 * (k : Int)) * (12 * (k : Int) + 1) - (12 * (k : Int) + 1) := by
    have : Q - (3 * (k : Int) + 1) = (Q - 3 * (k : Int)) - 1 := by omega
    rw [this, Int.sub_mul, Int.one_mul]
  omega

/-- Free run: if `occ4Cf k (stepPos12 k Q j off) = false` for all `j ∈ [a + 1, b]`, then
`IsBIter12 (occ4Cf k) (12*k+5) (b - a) (stepPos12 k Q a off) (stepPos12 k Q b off)`. -/
theorem free_run_bIter (k : Nat) (Q off : Int) (a b : Nat) (hab : a ≤ b)
    (hopen : ∀ j : Nat, a + 1 ≤ j → j ≤ b → occ4Cf k (stepPos12 k Q j off) = false) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (b - a) (stepPos12 k Q a off) (stepPos12 k Q b off) := by
  have hdiff : ∀ len : Nat,
      (∀ j : Nat, a + 1 ≤ j → j ≤ a + len → occ4Cf k (stepPos12 k Q j off) = false) →
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) len (stepPos12 k Q a off) (stepPos12 k Q (a + len) off) := by
    intro len
    induction len with
    | zero =>
      intro _; simp [IsBIter12]
    | succ len ih =>
      intro hop
      refine ⟨stepPos12 k Q (a + len) off, ih (fun j h1 h2 => hop j h1 (by omega)), ?_⟩
      unfold IsBStep12
      have hpos : stepPos12 k Q (a + len) off - (12 * (k : Int) + 5) =
          stepPos12 k Q (a + len + 1) off := stepPos12_sub_E k Q (a + len) off
      have hidx : a + (len + 1) = a + len + 1 := by omega
      rw [hpos, hidx]
      exact ⟨hop (a + len + 1) (by omega) (by omega), Int.le_refl _, fun x hx1 hx2 => by omega⟩
  have hba : a + (b - a) = b := by omega
  have hres := hdiff (b - a) (fun j h1 h2 => hopen j h1 (by omega))
  simpa [hba] using hres

/-- Single hit skipping `1` blocked box at step `j + 1`. -/
theorem hit1_bStep (k : Nat) (Q off : Int) (j : Nat)
    (hocc0 : occ4Cf k (stepPos12 k Q (j + 1) off) = true)
    (hopen1 : occ4Cf k (stepPos12 k Q (j + 1) (off - 1)) = false) :
    IsBStep12 (occ4Cf k) (12 * (k : Int) + 5) (stepPos12 k Q j off)
      (stepPos12 k Q (j + 1) (off - 1)) := by
  unfold IsBStep12
  have hsub := stepPos12_sub_E k Q j off
  have h1 : stepPos12 k Q (j + 1) (off - 1) = stepPos12 k Q (j + 1) off - 1 := by
    unfold stepPos12; omega
  rw [hsub]
  refine ⟨hopen1, by omega, ?_⟩
  intro x hx1 hx2
  have hx : x = stepPos12 k Q (j + 1) off := by omega
  rw [hx]; exact hocc0

/-- Single hit skipping `2` consecutive blocked boxes at step `j + 1`. -/
theorem hit2_bStep (k : Nat) (Q off : Int) (j : Nat)
    (hocc0 : occ4Cf k (stepPos12 k Q (j + 1) off) = true)
    (hocc1 : occ4Cf k (stepPos12 k Q (j + 1) (off - 1)) = true)
    (hopen2 : occ4Cf k (stepPos12 k Q (j + 1) (off - 2)) = false) :
    IsBStep12 (occ4Cf k) (12 * (k : Int) + 5) (stepPos12 k Q j off)
      (stepPos12 k Q (j + 1) (off - 2)) := by
  unfold IsBStep12
  have hsub := stepPos12_sub_E k Q j off
  have h1 : stepPos12 k Q (j + 1) (off - 1) = stepPos12 k Q (j + 1) off - 1 := by
    unfold stepPos12; omega
  have h2 : stepPos12 k Q (j + 1) (off - 2) = stepPos12 k Q (j + 1) off - 2 := by
    unfold stepPos12; omega
  rw [hsub]
  refine ⟨hopen2, by omega, ?_⟩
  intro x hx1 hx2
  have hx : x = stepPos12 k Q (j + 1) off ∨ x = stepPos12 k Q (j + 1) (off - 1) := by omega
  rcases hx with rfl | rfl
  · exact hocc0
  · exact hocc1

/-- Group transfer with 0 hits (`off -> off + 1`). -/
theorem group_walk_0 (k : Nat) (Q off : Int)
    (hopen : ∀ j : Nat, 1 ≤ j → j ≤ 3 * k → occ4Cf k (stepPos12 k Q j off) = false) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      (Q * (12 * (k : Int) + 1) + off)
      ((Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + (off + 1)) := by
  have h := free_run_bIter k Q off 0 (3 * k) (Nat.zero_le _) hopen
  have h0 : stepPos12 k Q 0 off = Q * (12 * (k : Int) + 1) + off := by
    unfold stepPos12; simp
  rw [h0, stepPos12_end, Nat.sub_zero] at h
  exact h

/-- Group transfer with 1 hit of length `d1 ∈ {1, 2}` at `j1 ∈ [1, 3*k]`. -/
theorem group_walk_1 (k : Nat) (Q off : Int) (j1 : Nat) (d1 : Int)
    (hj1_lo : 1 ≤ j1) (hj1_hi : j1 ≤ 3 * k)
    (hpre : ∀ j : Nat, 1 ≤ j → j ≤ j1 - 1 → occ4Cf k (stepPos12 k Q j off) = false)
    (hhit : IsBStep12 (occ4Cf k) (12 * (k : Int) + 5)
      (stepPos12 k Q (j1 - 1) off) (stepPos12 k Q j1 (off - d1)))
    (hpost : ∀ j : Nat, j1 + 1 ≤ j → j ≤ 3 * k → occ4Cf k (stepPos12 k Q j (off - d1)) = false) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      (Q * (12 * (k : Int) + 1) + off)
      ((Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + (off - d1 + 1)) := by
  have h1 := free_run_bIter k Q off 0 (j1 - 1) (Nat.zero_le _) hpre
  have h2 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) j1
      (stepPos12 k Q 0 off) (stepPos12 k Q j1 (off - d1)) := by
    have hj : (j1 - 1) + 1 = j1 := by omega
    rw [← hj]
    exact ⟨stepPos12 k Q (j1 - 1) off, by simpa [Nat.sub_zero] using h1, by simpa [hj] using hhit⟩
  have h3 := free_run_bIter k Q (off - d1) j1 (3 * k) hj1_hi hpost
  have hall := bIter12_add h2 h3
  have hlen : j1 + (3 * k - j1) = 3 * k := by omega
  have h0 : stepPos12 k Q 0 off = Q * (12 * (k : Int) + 1) + off := by
    unfold stepPos12; simp
  rw [hlen, h0, stepPos12_end] at hall
  exact hall

/-- Group transfer with 2 hits at `1 ≤ j1 < j2 ≤ 3*k`. -/
theorem group_walk_2 (k : Nat) (Q off : Int) (j1 j2 : Nat) (d1 d2 : Int)
    (hj1_lo : 1 ≤ j1) (hj12 : j1 < j2) (hj2_hi : j2 ≤ 3 * k)
    (hpre1 : ∀ j : Nat, 1 ≤ j → j ≤ j1 - 1 → occ4Cf k (stepPos12 k Q j off) = false)
    (hhit1 : IsBStep12 (occ4Cf k) (12 * (k : Int) + 5)
      (stepPos12 k Q (j1 - 1) off) (stepPos12 k Q j1 (off - d1)))
    (hmid : ∀ j : Nat, j1 + 1 ≤ j → j ≤ j2 - 1 → occ4Cf k (stepPos12 k Q j (off - d1)) = false)
    (hhit2 : IsBStep12 (occ4Cf k) (12 * (k : Int) + 5)
      (stepPos12 k Q (j2 - 1) (off - d1)) (stepPos12 k Q j2 (off - d1 - d2)))
    (hpost : ∀ j : Nat, j2 + 1 ≤ j → j ≤ 3 * k → occ4Cf k (stepPos12 k Q j (off - d1 - d2)) = false) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      (Q * (12 * (k : Int) + 1) + off)
      ((Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + (off - d1 - d2 + 1)) := by
  have h1 := free_run_bIter k Q off 0 (j1 - 1) (Nat.zero_le _) hpre1
  have h12 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) j1
      (stepPos12 k Q 0 off) (stepPos12 k Q j1 (off - d1)) := by
    have hj : (j1 - 1) + 1 = j1 := by omega
    rw [← hj]
    exact ⟨stepPos12 k Q (j1 - 1) off, by simpa [Nat.sub_zero] using h1, by simpa [hj] using hhit1⟩
  have h2 := free_run_bIter k Q (off - d1) j1 (j2 - 1) (by omega) hmid
  have h23 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) j2
      (stepPos12 k Q 0 off) (stepPos12 k Q j2 (off - d1 - d2)) := by
    have hcomb := bIter12_add h12 h2
    have hj : (j1 + (j2 - 1 - j1)) + 1 = j2 := by omega
    rw [← hj]
    exact ⟨stepPos12 k Q (j2 - 1) (off - d1), hcomb, by simpa [hj] using hhit2⟩
  have h3 := free_run_bIter k Q (off - d1 - d2) j2 (3 * k) hj2_hi hpost
  have hall := bIter12_add h23 h3
  have hlen : j2 + (3 * k - j2) = 3 * k := by omega
  have h0 : stepPos12 k Q 0 off = Q * (12 * (k : Int) + 1) + off := by
    unfold stepPos12; simp
  rw [hlen, h0, stepPos12_end] at hall
  exact hall

/-! ### Quantifier-free openness & hit reductions for `(Q, j, off)` -/

theorem stepPos12_divmod {k : Nat} {Q off : Int} {j : Nat} {w : Int}
    (hr0 : 0 ≤ off + w * (12 * (k : Int) + 1) - 4 * (j : Int))
    (hr1 : off + w * (12 * (k : Int) + 1) - 4 * (j : Int) < 12 * (k : Int) + 1) :
    stepPos12 k Q j off / (12 * (k : Int) + 1) = Q - w - (j : Int) ∧
    stepPos12 k Q j off % (12 * (k : Int) + 1) =
      off + w * (12 * (k : Int) + 1) - 4 * (j : Int) := by
  have hm : (0 : Int) < 12 * (k : Int) + 1 := by omega
  refine ediv_emod_of_eq hm hr0 hr1 ?_
  unfold stepPos12
  have h1 : (12 * (k : Int) + 1) * (Q - w - (j : Int)) =
      (Q - (j : Int)) * (12 * (k : Int) + 1) - w * (12 * (k : Int) + 1) := by
    have hsub : Q - w - (j : Int) = (Q - (j : Int)) - w := by omega
    rw [hsub, Int.mul_sub, Int.mul_comm (12 * (k : Int) + 1) (Q - (j : Int)),
      Int.mul_comm (12 * (k : Int) + 1) w]
  omega

/-- For `1 ≤ j ≤ 3*k` and `-5 ≤ off ≤ 4` (with `k ≥ 3`), the wrap `w ∈ {0, 1, 2}` is exhaustive. -/
theorem wrap_cases_12 {k : Nat} {off : Int} {j : Nat}
    (hoff1 : -5 ≤ off) (hoff2 : off ≤ 4) (hj1 : 1 ≤ j) (hj2 : j ≤ 3 * k) :
    (0 ≤ off - 4 * (j : Int) ∧ off - 4 * (j : Int) < 12 * (k : Int) + 1) ∨
    (0 ≤ off + (12 * (k : Int) + 1) - 4 * (j : Int) ∧
      off + (12 * (k : Int) + 1) - 4 * (j : Int) < 12 * (k : Int) + 1) ∨
    (0 ≤ off + 2 * (12 * (k : Int) + 1) - 4 * (j : Int) ∧
      off + 2 * (12 * (k : Int) + 1) - 4 * (j : Int) < 12 * (k : Int) + 1) := by
  omega

/-- Subtracting `j ∈ [0, M - 1]` from `x` modulo `M > 0` wraps at most once. -/
theorem sub_emod_cases {x M : Int} {j : Nat} (hM : 0 < M) (hjM : (j : Int) < M) :
    (0 ≤ x % M - (j : Int) ∧ (x - (j : Int)) % M = x % M - (j : Int) ∧
      (x - (j : Int)) / M = x / M) ∨
    (x % M - (j : Int) < 0 ∧ (x - (j : Int)) % M = x % M + M - (j : Int) ∧
      (x - (j : Int)) / M = x / M - 1) := by
  have hu0 : 0 ≤ x % M := Int.emod_nonneg x (by omega)
  have hu1 : x % M < M := Int.emod_lt_of_pos x hM
  have hdivmod : M * (x / M) + x % M = x := by
    have hdef := Int.emod_def x M
    omega
  by_cases h : 0 ≤ x % M - (j : Int)
  · left
    have hdm := ediv_emod_of_eq hM h (by omega)
      (show x - (j : Int) = M * (x / M) + (x % M - (j : Int)) by omega)
    exact ⟨h, hdm.2, hdm.1⟩
  · right
    have hdm := ediv_emod_of_eq hM (by omega) (by omega)
      (show x - (j : Int) = M * (x / M - 1) + (x % M + M - (j : Int)) by
        rw [Int.mul_sub, Int.mul_one]; omega)
    exact ⟨by omega, hdm.2, hdm.1⟩

/-- Direct check that `occ4Cf k x = false` follows from excluding Symbols 1, 2, 3, 4. -/
theorem occ4Cf_eq_false_of_ne {k : Nat} {x q r : Int}
    (hq : x / (12 * (k : Int) + 1) = q)
    (hr : x % (12 * (k : Int) + 1) = r)
    (h1 : r ≠ 0)
    (h2 : r ≠ 1 + q % (12 * (k : Int) + 1))
    (h3 : ¬ (q % (6 * (k : Int) + 1) < 6 * (k : Int) ∧
      r = 1 + 2 * (q % (6 * (k : Int) + 1)) +
        (if ((q / (6 * (k : Int) + 1)) % (12 * (k : Int) + 1)) % 2 = 0 ∧
            (q / (6 * (k : Int) + 1)) % (12 * (k : Int) + 1) ≤
              2 * (q % (6 * (k : Int) + 1))
         then 1 else 0)))
    (h4 : ¬ (q % (4 * (k : Int) + 1) < 4 * (k : Int) ∧
      r = 3 * (q % (4 * (k : Int) + 1)) +
        fourthCorridorVInt k (-(q / (4 * (k : Int) + 1))) (q % (4 * (k : Int) + 1)))) :
    occ4Cf k x = false := by
  dsimp only [occ4Cf, lowerLabelCf]
  rw [hq, hr]
  simp only [h1, h2, h3, h4, ↓reduceIte]
  rfl

/-- Direct check that `occ4Cf k x = true` from any single symbol hit (1, 2, 3, or 4). -/
theorem occ4Cf_eq_true_of_s1 {k : Nat} {x : Int}
    (h1 : x % (12 * (k : Int) + 1) = 0) : occ4Cf k x = true := by
  dsimp only [occ4Cf, lowerLabelCf]
  simp [h1]

theorem occ4Cf_eq_true_of_s2 {k : Nat} {x q r : Int}
    (hq : x / (12 * (k : Int) + 1) = q)
    (hr : x % (12 * (k : Int) + 1) = r)
    (h2 : r = 1 + q % (12 * (k : Int) + 1)) : occ4Cf k x = true := by
  dsimp only [occ4Cf, lowerLabelCf]
  rw [hq, hr]
  split <;> rfl

theorem occ4Cf_eq_true_of_s3 {k : Nat} {x q r : Int}
    (hq : x / (12 * (k : Int) + 1) = q)
    (hr : x % (12 * (k : Int) + 1) = r)
    (h3 : q % (6 * (k : Int) + 1) < 6 * (k : Int) ∧
      r = 1 + 2 * (q % (6 * (k : Int) + 1)) +
        (if ((q / (6 * (k : Int) + 1)) % (12 * (k : Int) + 1)) % 2 = 0 ∧
            (q / (6 * (k : Int) + 1)) % (12 * (k : Int) + 1) ≤
              2 * (q % (6 * (k : Int) + 1))
         then 1 else 0)) : occ4Cf k x = true := by
  dsimp only [occ4Cf, lowerLabelCf]
  rw [hq, hr]
  split
  · rfl
  · split <;> rfl

theorem occ4Cf_eq_true_of_s4 {k : Nat} {x q r : Int}
    (hq : x / (12 * (k : Int) + 1) = q)
    (hr : x % (12 * (k : Int) + 1) = r)
    (h4 : q % (4 * (k : Int) + 1) < 4 * (k : Int) ∧
      r = 3 * (q % (4 * (k : Int) + 1)) +
        fourthCorridorVInt k (-(q / (4 * (k : Int) + 1))) (q % (4 * (k : Int) + 1))) :
    occ4Cf k x = true := by
  dsimp only [occ4Cf, lowerLabelCf]
  rw [hq, hr]
  repeat (first | rfl | split)

/-- Upper envelope bound: `R_g ≤ 4` for all `g` (via Symbol 1 alone at `j = 1`). -/
theorem upper_envelope_step (k : Nat) (hk : 3 ≤ k) (Q : Int)
    {t_end : Int}
    (hiter : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      (Q * (12 * (k : Int) + 1) + 4) t_end) :
    t_end ≤ (Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + 4 := by
  have hstep1 : ∀ b1 : Int,
      IsBStep12 (occ4Cf k) (12 * (k : Int) + 5) (Q * (12 * (k : Int) + 1) + 4) b1 →
      b1 ≤ stepPos12 k Q 1 3 := by
    intro b1 hb1
    have h0 : Q * (12 * (k : Int) + 1) + 4 - (12 * (k : Int) + 5) = stepPos12 k Q 1 4 := by
      have := stepPos12_sub_E k Q 0 4
      unfold stepPos12 at this ⊢; simp at this ⊢; omega
    have hocc0 : occ4Cf k (stepPos12 k Q 1 4) = true := by
      apply occ4Cf_eq_true_of_s1
      have hdm := stepPos12_divmod (k := k) (Q := Q) (off := 4) (j := 1) (w := 0) (by omega) (by omega)
      simpa using hdm.2
    have hle4 : b1 ≤ stepPos12 k Q 1 4 := by rw [← h0]; exact hb1.2.1
    have hne4 : b1 ≠ stepPos12 k Q 1 4 := by
      intro heq
      have hopen := hb1.1
      rw [heq, hocc0] at hopen
      cases hopen
    have h3 : stepPos12 k Q 1 3 = stepPos12 k Q 1 4 - 1 := by unfold stepPos12; omega
    omega
  have hle_ind : ∀ len : Nat, ∀ t : Int,
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (len + 1) (Q * (12 * (k : Int) + 1) + 4) t →
      t ≤ stepPos12 k Q (len + 1) 3 := by
    intro len
    induction len with
    | zero =>
      intro t ht
      rcases ht with ⟨t0, ht0, hst⟩
      simp only [IsBIter12] at ht0
      subst ht0
      exact hstep1 t hst
    | succ len ih =>
      intro t ht
      rcases ht with ⟨tprev, hprev, hst⟩
      have hle_prev : tprev ≤ stepPos12 k Q (len + 1) 3 := ih tprev hprev
      have hle_cur : t ≤ tprev - (12 * (k : Int) + 5) := hst.2.1
      have hsub := stepPos12_sub_E k Q (len + 1) 3
      omega
  have hkpos : 3 * k = (3 * k - 1) + 1 := by omega
  rw [hkpos] at hiter
  have hres := hle_ind (3 * k - 1) t_end hiter
  rw [← hkpos, stepPos12_end] at hres
  exact hres

end SelfBanningRowsOpeningRunDeparture
