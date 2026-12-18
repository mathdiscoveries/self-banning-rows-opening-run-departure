/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.TwelveKBase

/-!
# Verified Pure-Kernel 2D Fourier–Motzkin Symbolic Checker (`TwelveKReflect`)

Implements a self-contained, zero-float, pure-`Int` 2D Fourier–Motzkin unsatisfiability
checker (sound, though not complete over all integer linear systems) over `(m, t) ∈ ℤ²`
(representing `k = 2*m + parity` and block index `t`), together with CPS branching combinators
and symbolic soundness for `fourthCorridorVInt` from `TwelveKBase`.

Occupancy and backward-iteration soundness against `occ4Cf` and `IsBIter12` is established on
top of this layer in `TwelveKChecker.lean`, whose `merge_of_chain_and_terminal` theorem
requires both the regime-chain check (`checkRegimeChain`) and the terminal-group check
(`checkTerminalR`) to succeed. `TwelveKTables.lean` invokes `merge_of_chain_and_terminal`
using the declarative regime and terminal upper-envelope tables in `TwelveKEven.lean`
(34 regimes and 4 terminal groups: `even_valid`, `term_even_ok`) and `TwelveKOdd.lean`
(35 regimes and 4 terminal groups: `odd_valid`, `term_odd_ok`), all verified in pure Lean 4
kernel `decide` (zero `native_decide`, zero `sorry`, zero `axiom`, zero Mathlib).

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### 1. Two-variable affine forms `a * m + b * t + c` -/

structure Aff2 where
  a : Int
  b : Int
  c : Int
  deriving Repr, DecidableEq

namespace Aff2

def eval (L : Aff2) (m t : Int) : Int := L.a * m + L.b * t + L.c
def const (c : Int) : Aff2 := ⟨0, 0, c⟩
def mVar : Aff2 := ⟨1, 0, 0⟩
def tVar : Aff2 := ⟨0, 1, 0⟩
def add (X Y : Aff2) : Aff2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c⟩
def sub (X Y : Aff2) : Aff2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c⟩
def neg (X : Aff2) : Aff2 := ⟨-X.a, -X.b, -X.c⟩
def scale (k : Int) (X : Aff2) : Aff2 := ⟨k * X.a, k * X.b, k * X.c⟩
def addC (X : Aff2) (d : Int) : Aff2 := ⟨X.a, X.b, X.c + d⟩

theorem eval_const (c m t : Int) : (const c).eval m t = c := by
  simp [eval, const]

theorem eval_mVar (m t : Int) : mVar.eval m t = m := by
  simp [eval, mVar]

theorem eval_tVar (m t : Int) : tVar.eval m t = t := by
  simp [eval, tVar]

theorem eval_add (X Y : Aff2) (m t : Int) : (X.add Y).eval m t = X.eval m t + Y.eval m t := by
  simp only [eval, add, Int.add_mul]; omega

theorem eval_sub (X Y : Aff2) (m t : Int) : (X.sub Y).eval m t = X.eval m t - Y.eval m t := by
  simp only [eval, sub, Int.sub_mul]; omega

theorem eval_neg (X : Aff2) (m t : Int) : X.neg.eval m t = -(X.eval m t) := by
  simp only [eval, neg, Int.neg_mul]; omega

theorem eval_scale (k : Int) (X : Aff2) (m t : Int) :
    (X.scale k).eval m t = k * X.eval m t := by
  simp only [eval, scale, Int.mul_add, Int.mul_assoc]

theorem eval_addC (X : Aff2) (d m t : Int) : (X.addC d).eval m t = X.eval m t + d := by
  simp only [eval, addC]; omega

end Aff2

/-! ### 2. Pure-`Int` 2D Fourier–Motzkin infeasibility engine -/

def DomHolds (dom : List Aff2) (st : Option (Int × Int)) (m t : Int) : Prop :=
  (∀ L, L ∈ dom → 0 ≤ L.eval m t) ∧ (∀ p, st = some p → t = p.1 * m + p.2)

theorem int_fm_cancel_1d (a1 c1 A2 c2 m : Int) :
    A2 * (a1 * m + c1) + a1 * ((-A2) * m + c2) = A2 * c1 + a1 * c2 := by
  rw [Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have h1 : A2 * (a1 * m) = a1 * (A2 * m) := by
    rw [← Int.mul_assoc, Int.mul_comm A2 a1, Int.mul_assoc]
  omega

theorem int_fm_cancel_2d (a1 b1 c1 a2 B2 c2 m t : Int) :
    B2 * (a1 * m + b1 * t + c1) + b1 * (a2 * m + (-B2) * t + c2) =
      (B2 * a1 + b1 * a2) * m + (B2 * c1 + b1 * c2) := by
  rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.add_mul, ← Int.mul_assoc B2 a1 m, ← Int.mul_assoc b1 a2 m]
  have ht : B2 * (b1 * t) = b1 * (B2 * t) := by
    rw [← Int.mul_assoc, Int.mul_comm B2 b1, Int.mul_assoc]
  omega

def isUnsat1DAux : List (Int × Int) → Option (Int × Int) → Option (Int × Int) → Bool
  | [], some (a1, c1), some (A2, c2) => decide (A2 * c1 + a1 * c2 < 0)
  | [], _, _ => false
  | (a, c) :: rest, lo, hi =>
    if a == 0 then
      if c < 0 then true else isUnsat1DAux rest lo hi
    else if 0 < a then
      let lo' := match lo with
        | none => some (a, c)
        | some (a0, c0) => if c * a0 < c0 * a then some (a, c) else some (a0, c0)
      isUnsat1DAux rest lo' hi
    else
      let A := -a
      let hi' := match hi with
        | none => some (A, c)
        | some (A0, c0) => if c * A0 < c0 * A then some (A, c) else some (A0, c0)
      isUnsat1DAux rest lo hi'

def isUnsat1D (xs : List (Int × Int)) : Bool := isUnsat1DAux xs none none

theorem isUnsat1DAux_sound (xs : List (Int × Int)) (m : Int) :
    ∀ (lo hi : Option (Int × Int)),
      (∀ p, p ∈ xs → 0 ≤ p.1 * m + p.2) →
      (∀ a1 c1, lo = some (a1, c1) → 0 < a1 ∧ 0 ≤ a1 * m + c1) →
      (∀ A2 c2, hi = some (A2, c2) → 0 < A2 ∧ 0 ≤ (-A2) * m + c2) →
      isUnsat1DAux xs lo hi = true → False := by
  induction xs with
  | nil =>
    intro lo hi _ hlo hhi htrue
    cases lo with
    | none => simp [isUnsat1DAux] at htrue
    | some p1 =>
      cases hi with
      | none => simp [isUnsat1DAux] at htrue
      | some p2 =>
        rcases p1 with ⟨a1, c1⟩
        rcases p2 with ⟨A2, c2⟩
        simp only [isUnsat1DAux, decide_eq_true_eq] at htrue
        have ⟨ha1, hle1⟩ := hlo a1 c1 rfl
        have ⟨hA2, hle2⟩ := hhi A2 c2 rfl
        have hp1 : 0 ≤ A2 * (a1 * m + c1) := Int.mul_nonneg (by omega) hle1
        have hp2 : 0 ≤ a1 * ((-A2) * m + c2) := Int.mul_nonneg (by omega) hle2
        have hsum := int_fm_cancel_1d a1 c1 A2 c2 m
        omega
  | cons hd rest ih =>
    rcases hd with ⟨a, c⟩
    intro lo hi hxs hlo hhi htrue
    have hhd : 0 ≤ a * m + c := hxs (a, c) (by simp)
    have hrest : ∀ p, p ∈ rest → 0 ≤ p.1 * m + p.2 := fun p hp => hxs p (by simp [hp])
    unfold isUnsat1DAux at htrue
    by_cases ha0 : a = 0
    · simp only [ha0, beq_self_eq_true, ↓reduceIte] at htrue
      by_cases hc : c < 0
      · simp [ha0] at hhd; omega
      · simp only [hc, ↓reduceIte] at htrue
        exact ih lo hi hrest hlo hhi htrue
    · have hbeq : (a == 0) = false := beq_false_of_ne ha0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htrue
      by_cases hapos : 0 < a
      · simp only [hapos, ↓reduceIte] at htrue
        apply ih _ hi hrest _ hhi htrue
        intro a1 c1 heq
        cases lo with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨hapos, hhd⟩
        | some p0 =>
          rcases p0 with ⟨a0, c0⟩
          by_cases hcmp : c * a0 < c0 * a
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨hapos, hhd⟩
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hlo a0 c0 rfl
      · simp only [hapos, ↓reduceIte] at htrue
        apply ih lo _ hrest hlo _ htrue
        intro A2 c2 heq
        have hApos : 0 < -a := by omega
        have hAhd : 0 ≤ -(-a) * m + c := by simpa [Int.neg_neg] using hhd
        cases hi with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact ⟨hApos, hAhd⟩
        | some p0 =>
          rcases p0 with ⟨A0, c0⟩
          by_cases hcmp : c * A0 < c0 * (-a)
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨hApos, hAhd⟩
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hhi A0 c0 rfl

theorem isUnsat1D_sound {xs : List (Int × Int)} {m : Int}
    (hxs : ∀ p, p ∈ xs → 0 ≤ p.1 * m + p.2) (h : isUnsat1D xs = true) : False :=
  isUnsat1DAux_sound xs m none none hxs (by simp) (by simp) h

def partitionB : List Aff2 → List (Int × Int) × List Aff2 × List (Int × Int × Int)
  | [] => ([], [], [])
  | L :: rest =>
    let (zs, ps, ns) := partitionB rest
    if L.b == 0 then ((L.a, L.c) :: zs, ps, ns)
    else if 0 < L.b then (zs, L :: ps, ns)
    else (zs, ps, (L.a, -L.b, L.c) :: ns)

theorem partitionB_sound (dom : List Aff2) (m t : Int)
    (hdom : ∀ L, L ∈ dom → 0 ≤ L.eval m t) :
    let r := partitionB dom
    (∀ p, p ∈ r.1 → 0 ≤ p.1 * m + p.2) ∧
    (∀ L, L ∈ r.2.1 → 0 < L.b ∧ 0 ≤ L.eval m t) ∧
    (∀ q, q ∈ r.2.2 → 0 < q.2.1 ∧ 0 ≤ q.1 * m + (-q.2.1) * t + q.2.2) := by
  induction dom with
  | nil => simp [partitionB]
  | cons L rest ih =>
    have hL : 0 ≤ L.eval m t := hdom L (by simp)
    have hrest := ih (fun X hX => hdom X (by simp [hX]))
    rcases hrest with ⟨hz, hp, hn⟩
    simp only [partitionB]
    by_cases hb0 : L.b = 0
    · simp only [hb0, beq_self_eq_true, ↓reduceIte]
      refine ⟨?_, hp, hn⟩
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hmem
      · simp only [Aff2.eval, hb0, Int.zero_mul, Int.add_zero] at hL; exact hL
      · exact hz p hmem
    · have hbeq : (L.b == 0) = false := beq_false_of_ne hb0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hbpos : 0 < L.b
      · simp only [hbpos, ↓reduceIte]
        refine ⟨hz, ?_, hn⟩
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hmem
        · exact ⟨hbpos, hL⟩
        · exact hp X hmem
      · simp only [hbpos, ↓reduceIte]
        refine ⟨hz, hp, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · dsimp only
          refine ⟨by omega, ?_⟩
          simp only [Int.neg_neg]
          exact hL
        · exact hn q hmem

def isUnsat (dom : List Aff2) (st : Option (Int × Int)) : Bool :=
  match st with
  | some (ca, da) =>
    isUnsat1D (dom.map fun L => (L.a + L.b * ca, L.c + L.b * da))
  | none =>
    let (zs, ps, ns) := partitionB dom
    if isUnsat1D zs then true
    else
      let pairs := ps.flatMap fun L1 =>
        ns.map fun (a2, B2, c2) => (B2 * L1.a + L1.b * a2, B2 * L1.c + L1.b * c2)
      isUnsat1D (zs ++ pairs)

theorem isUnsat_sound {dom : List Aff2} {st : Option (Int × Int)} {m t : Int}
    (hdom : DomHolds dom st m t) (h : isUnsat dom st = true) : False := by
  rcases hdom with ⟨hineq, hst⟩
  cases st with
  | some p =>
    rcases p with ⟨ca, da⟩
    have ht : t = ca * m + da := hst (ca, da) rfl
    simp only [isUnsat] at h
    apply isUnsat1D_sound (m := m) _ h
    intro q hq
    rcases List.mem_map.mp hq with ⟨L, hLmem, rfl⟩
    have hL := hineq L hLmem
    simp only [Aff2.eval, ht] at hL
    dsimp only
    have heq : (L.a + L.b * ca) * m + (L.c + L.b * da) = L.a * m + L.b * (ca * m + da) + L.c := by
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    omega
  | none =>
    simp only [isUnsat] at h
    have ⟨hz, hp, hn⟩ := partitionB_sound dom m t hineq
    by_cases h1 : isUnsat1D (partitionB dom).1 = true
    · exact isUnsat1D_sound hz h1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      apply isUnsat1D_sound (m := m) _ h
      intro q hq
      rcases List.mem_append.mp hq with hqz | hqp
      · exact hz q hqz
      · rcases List.mem_flatMap.mp hqp with ⟨L1, hL1, hmap⟩
        rcases List.mem_map.mp hmap with ⟨⟨a2, B2, c2⟩, h2, rfl⟩
        have ⟨hb1, hle1⟩ := hp L1 hL1
        have h2' := hn (a2, B2, c2) h2
        dsimp only at h2' ⊢
        rcases h2' with ⟨hB2, hle2⟩
        have hp1 : 0 ≤ B2 * L1.eval m t := Int.mul_nonneg (by omega) hle1
        have hp2 : 0 ≤ L1.b * (a2 * m + (-B2) * t + c2) := Int.mul_nonneg (by omega) hle2
        have hsum := int_fm_cancel_2d L1.a L1.b L1.c a2 B2 c2 m t
        simp only [Aff2.eval] at hp1
        omega

/-! ### 3. Derived predicates: `alwaysGe0`, `alwaysGt0`, `alwaysLt0`, `alwaysEq0`, `alwaysNe0`, `exactDivConst` -/

def alwaysGe0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Bool :=
  isUnsat (E.neg.addC (-1) :: dom) st

def alwaysGt0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Bool :=
  isUnsat (E.neg :: dom) st

def alwaysLt0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Bool :=
  isUnsat (E :: dom) st

def alwaysEq0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Bool :=
  alwaysGe0 dom st E && alwaysGe0 dom st E.neg

theorem alwaysGe0_sound {dom st E m t} (hdom : DomHolds dom st m t)
    (h : alwaysGe0 dom st E = true) : 0 ≤ E.eval m t := by
  by_cases hle : 0 ≤ E.eval m t
  · exact hle
  · exfalso
    apply isUnsat_sound (dom := E.neg.addC (-1) :: dom) (st := st) (m := m) (t := t) _ h
    refine ⟨fun L hL => ?_, hdom.2⟩
    rcases List.mem_cons.mp hL with rfl | hmem
    · rw [Aff2.eval_addC, Aff2.eval_neg]; omega
    · exact hdom.1 L hmem

theorem alwaysGt0_sound {dom st E m t} (hdom : DomHolds dom st m t)
    (h : alwaysGt0 dom st E = true) : 0 < E.eval m t := by
  by_cases hlt : 0 < E.eval m t
  · exact hlt
  · exfalso
    apply isUnsat_sound (dom := E.neg :: dom) (st := st) (m := m) (t := t) _ h
    refine ⟨fun L hL => ?_, hdom.2⟩
    rcases List.mem_cons.mp hL with rfl | hmem
    · rw [Aff2.eval_neg]; omega
    · exact hdom.1 L hmem

theorem alwaysLt0_sound {dom st E m t} (hdom : DomHolds dom st m t)
    (h : alwaysLt0 dom st E = true) : E.eval m t < 0 := by
  by_cases hlt : E.eval m t < 0
  · exact hlt
  · exfalso
    apply isUnsat_sound (dom := E :: dom) (st := st) (m := m) (t := t) _ h
    refine ⟨fun L hL => ?_, hdom.2⟩
    rcases List.mem_cons.mp hL with rfl | hmem
    · omega
    · exact hdom.1 L hmem

theorem alwaysEq0_sound {dom st E m t} (hdom : DomHolds dom st m t)
    (h : alwaysEq0 dom st E = true) : E.eval m t = 0 := by
  simp only [alwaysEq0, Bool.and_eq_true] at h
  have h1 := alwaysGe0_sound hdom h.1
  have h2 := alwaysGe0_sound hdom h.2
  rw [Aff2.eval_neg] at h2
  omega

theorem int_ne_zero_of_dvd_mod {g x c : Int} (hx : g ∣ x) (hc : c % g ≠ 0) : x + c ≠ 0 := by
  intro heq
  rcases hx with ⟨q, hq⟩
  have hceq : c = g * (-q) := by rw [Int.mul_neg]; omega
  rw [hceq, Int.mul_emod_right] at hc
  exact hc rfl

def alwaysNe0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Bool :=
  if alwaysGt0 dom st E || alwaysLt0 dom st E then true
  else match st with
  | some (ca, da) =>
    let a1 := E.a + E.b * ca
    let c1 := E.c + E.b * da
    if a1 == 0 then c1 != 0
    else c1 % (a1.natAbs : Int) != 0
  | none =>
    let g := Nat.gcd E.a.natAbs E.b.natAbs
    if 0 < g then E.c % (g : Int) != 0 else false

theorem alwaysNe0_sound {dom st E m t} (hdom : DomHolds dom st m t)
    (h : alwaysNe0 dom st E = true) : E.eval m t ≠ 0 := by
  unfold alwaysNe0 at h
  cases hsign : (alwaysGt0 dom st E || alwaysLt0 dom st E)
  · simp only [hsign, Bool.false_eq_true, ↓reduceIte] at h
    cases st with
    | some p =>
      rcases p with ⟨ca, da⟩
      have ht : t = ca * m + da := hdom.2 (ca, da) rfl
      have heval : E.eval m t = (E.a + E.b * ca) * m + (E.c + E.b * da) := by
        simp only [Aff2.eval, ht, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
      rw [heval]
      by_cases ha1 : E.a + E.b * ca = 0
      · simp only [ha1, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at h
        simpa [ha1] using h
      · have hbeq : ((E.a + E.b * ca) == 0) = false := beq_false_of_ne ha1
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h
        have hdvd1 : ((E.a + E.b * ca).natAbs : Int) ∣ (E.a + E.b * ca) :=
          Int.natAbs_dvd.mpr (Int.dvd_refl _)
        exact int_ne_zero_of_dvd_mod (Int.dvd_mul_of_dvd_left hdvd1) h
    | none =>
      simp only [] at h
      by_cases hg : 0 < Nat.gcd E.a.natAbs E.b.natAbs
      · simp only [hg, ↓reduceIte, bne_iff_ne] at h
        have ha : ((Nat.gcd E.a.natAbs E.b.natAbs : Nat) : Int) ∣ E.a :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
        have hb : ((Nat.gcd E.a.natAbs E.b.natAbs : Nat) : Int) ∣ E.b :=
          Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
        have hab : ((Nat.gcd E.a.natAbs E.b.natAbs : Nat) : Int) ∣ (E.a * m + E.b * t) :=
          Int.dvd_add (Int.dvd_mul_of_dvd_left ha) (Int.dvd_mul_of_dvd_left hb)
        exact int_ne_zero_of_dvd_mod hab h
      · simp only [hg, ↓reduceIte] at h
        cases h
  · rcases Bool.or_eq_true_iff.mp hsign with hgt | hlt
    · have := alwaysGt0_sound hdom hgt; omega
    · have := alwaysLt0_sound hdom hlt; omega

inductive DivRes where
  | always (q : Aff2)
  | never
  | maybe
  deriving Repr, DecidableEq

def exactDivConst (st : Option (Int × Int)) (E : Aff2) (den : Int) : DivRes :=
  match st with
  | some (ca, da) =>
    let a1 := E.a + E.b * ca
    let c1 := E.c + E.b * da
    if a1 % den == 0 && c1 % den == 0 then .always ⟨a1 / den, 0, c1 / den⟩
    else if a1 % den == 0 then .never
    else .maybe
  | none =>
    if E.a % den == 0 && E.b % den == 0 && E.c % den == 0 then
      .always ⟨E.a / den, E.b / den, E.c / den⟩
    else if E.a % den == 0 && E.b % den == 0 then .never
    else .maybe

theorem int_eq_mul_ediv_of_emod_zero {x d : Int} (h : x % d = 0) : x = d * (x / d) := by
  have hdef := Int.emod_def x d
  omega

theorem exactDivConst_always_sound {dom st E den Q m t} (hdom : DomHolds dom st m t)
    (h : exactDivConst st E den = .always Q) : E.eval m t = den * Q.eval m t := by
  unfold exactDivConst at h
  cases st with
  | some p =>
    rcases p with ⟨ca, da⟩
    have ht : t = ca * m + da := hdom.2 (ca, da) rfl
    have heval : E.eval m t = (E.a + E.b * ca) * m + (E.c + E.b * da) := by
      simp only [Aff2.eval, ht, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    cases hc : ((E.a + E.b * ca) % den == 0 && (E.c + E.b * da) % den == 0)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : ((E.a + E.b * ca) % den == 0) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at h <;> cases h
    · simp only [hc, ↓reduceIte, DivRes.always.injEq] at h
      subst h
      have ⟨ha0, hc0⟩ := Bool.and_eq_true_iff.mp hc
      have ha := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp ha0)
      have hc' := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hc0)
      rw [heval]
      simp only [Aff2.eval, Int.zero_mul, Int.add_zero]
      rw [Int.mul_add, ← Int.mul_assoc, ← ha, ← hc']
  | none =>
    cases hc : (E.a % den == 0 && E.b % den == 0 && E.c % den == 0)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (E.a % den == 0 && E.b % den == 0) <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at h <;> cases h
    · simp only [hc, ↓reduceIte, DivRes.always.injEq] at h
      subst h
      have ⟨hab, hc0⟩ := Bool.and_eq_true_iff.mp hc
      have ⟨ha0, hb0⟩ := Bool.and_eq_true_iff.mp hab
      have ha := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp ha0)
      have hb := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hb0)
      have hc' := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hc0)
      simp only [Aff2.eval, Int.mul_add, ← Int.mul_assoc, ← ha, ← hb, ← hc']

theorem exactDivConst_never_sound {dom st E den m t} (hdom : DomHolds dom st m t)
    (h : exactDivConst st E den = .never) : ∀ q : Int, E.eval m t ≠ den * q := by
  intro q heq
  unfold exactDivConst at h
  cases st with
  | some p =>
    rcases p with ⟨ca, da⟩
    have ht : t = ca * m + da := hdom.2 (ca, da) rfl
    have heval : E.eval m t = (E.a + E.b * ca) * m + (E.c + E.b * da) := by
      simp only [Aff2.eval, ht, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    cases hc : ((E.a + E.b * ca) % den == 0 && (E.c + E.b * da) % den == 0)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : ((E.a + E.b * ca) % den == 0)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · have hne : (E.c + E.b * da) % den ≠ 0 := by
          intro hz
          have : ((E.a + E.b * ca) % den == 0 && (E.c + E.b * da) % den == 0) = true := by
            simp [ha, hz]
          rw [hc] at this; cases this
        have ha' := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp ha)
        have hceq : E.c + E.b * da = den * (q - ((E.a + E.b * ca) / den) * m) := by
          rw [Int.mul_sub, ← Int.mul_assoc, ← ha']; omega
        rw [hceq, Int.mul_emod_right] at hne
        exact hne rfl
    · simp only [hc, ↓reduceIte] at h; cases h
  | none =>
    cases hc : (E.a % den == 0 && E.b % den == 0 && E.c % den == 0)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hab : (E.a % den == 0 && E.b % den == 0)
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · have hne : E.c % den ≠ 0 := by
          intro hz
          have : (E.a % den == 0 && E.b % den == 0 && E.c % den == 0) = true := by
            simp [hab, hz]
          rw [hc] at this; cases this
        have ⟨ha0, hb0⟩ := Bool.and_eq_true_iff.mp hab
        have ha' := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp ha0)
        have hb' := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hb0)
        simp only [Aff2.eval] at heq
        have hceq : E.c = den * (q - (E.a / den) * m - (E.b / den) * t) := by
          rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← ha', ← hb']; omega
        rw [hceq, Int.mul_emod_right] at hne
        exact hne rfl
    · simp only [hc, ↓reduceIte] at h; cases h

/-! ### 4. CPS branching combinators (`branchAddGe0`, `branchSign`, `branchDivMod`, `branchCorridorV`) -/

def addGe0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2) : Option (List Aff2) :=
  if alwaysGe0 dom st E then some dom
  else
    let nd := E :: dom
    if isUnsat nd st then none else some nd

def branchAddGe0 (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2)
    (cont : List Aff2 → Bool) : Bool :=
  match addGe0 dom st E with
  | none => true
  | some d => cont d

theorem branchAddGe0_sound {dom st E cont m t} {P : Prop}
    (hdom : DomHolds dom st m t) (hE : 0 ≤ E.eval m t)
    (h : branchAddGe0 dom st E cont = true)
    (hk : ∀ d, DomHolds d st m t → cont d = true → P) : P := by
  unfold branchAddGe0 addGe0 at h
  cases h1 : alwaysGe0 dom st E
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    have hnd : DomHolds (E :: dom) st m t := by
      refine ⟨fun L hL => ?_, hdom.2⟩
      rcases List.mem_cons.mp hL with rfl | hmem
      · exact hE
      · exact hdom.1 L hmem
    cases h2 : isUnsat (E :: dom) st
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      exact hk (E :: dom) hnd h
    · exact False.elim (isUnsat_sound hnd h2)
  · simp only [h1, ↓reduceIte] at h
    exact hk dom hdom h

def branchSign (dom : List Aff2) (st : Option (Int × Int)) (E : Aff2)
    (onGe : List Aff2 → Bool) (onLt : List Aff2 → Bool) : Bool :=
  if alwaysGe0 dom st E then onGe dom
  else if alwaysLt0 dom st E then onLt dom
  else branchAddGe0 dom st E onGe && branchAddGe0 dom st (E.neg.addC (-1)) onLt

theorem branchSign_sound {dom st E onGe onLt m t} {P : Prop}
    (hdom : DomHolds dom st m t)
    (h : branchSign dom st E onGe onLt = true)
    (hGe : ∀ d, DomHolds d st m t → 0 ≤ E.eval m t → onGe d = true → P)
    (hLt : ∀ d, DomHolds d st m t → E.eval m t < 0 → onLt d = true → P) : P := by
  unfold branchSign at h
  cases h1 : alwaysGe0 dom st E
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : alwaysLt0 dom st E
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hsign : 0 ≤ E.eval m t
      · exact branchAddGe0_sound hdom hsign h.1 (fun d hd hc => hGe d hd hsign hc)
      · have hneg : 0 ≤ (E.neg.addC (-1)).eval m t := by
          rw [Aff2.eval_addC, Aff2.eval_neg]; omega
        exact branchAddGe0_sound hdom hneg h.2 (fun d hd hc => hLt d hd (by omega) hc)
    · simp only [h2, ↓reduceIte] at h
      exact hLt dom hdom (alwaysLt0_sound hdom h2) h
  · simp only [h1, ↓reduceIte] at h
    exact hGe dom hdom (alwaysGe0_sound hdom h1) h

def intRangeAux (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intRangeAux (lo + 1) n

def intRange (lo hi : Int) : List Int :=
  if lo ≤ hi then intRangeAux lo (hi - lo + 1).toNat else []

theorem mem_intRangeAux {n : Nat} :
    ∀ {lo q : Int}, lo ≤ q → q < lo + (n : Int) → q ∈ intRangeAux lo n := by
  induction n with
  | zero => intro lo q h1 h2; omega
  | succ n ih =>
    intro lo q h1 h2
    simp only [intRangeAux]
    by_cases hq : q = lo
    · subst hq; simp
    · right
      exact ih (by omega) (by omega)

theorem mem_intRange {lo hi q : Int} (h1 : lo ≤ q) (h2 : q ≤ hi) : q ∈ intRange lo hi := by
  unfold intRange
  have hle : lo ≤ hi := by omega
  simp only [hle, ↓reduceIte]
  apply mem_intRangeAux h1
  omega

def branchDivMod (dom : List Aff2) (st : Option (Int × Int)) (E M : Aff2) (qLo qHi : Int)
    (cont : List Aff2 → Int → Aff2 → Bool) : Bool :=
  alwaysGe0 dom st (E.sub (M.scale qLo)) &&
  alwaysGe0 dom st (((M.scale (qHi + 1)).sub E).addC (-1)) &&
  (intRange qLo qHi).all fun q =>
    let rem := E.sub (M.scale q)
    branchAddGe0 dom st rem fun d1 =>
      branchAddGe0 d1 st ((M.sub rem).addC (-1)) fun d2 =>
        cont d2 q rem

theorem branchDivMod_sound {dom st E M qLo qHi cont m t} {P : Prop}
    (hdom : DomHolds dom st m t) (hM : 0 < M.eval m t)
    (h : branchDivMod dom st E M qLo qHi cont = true)
    (hk : ∀ d q rem, DomHolds d st m t →
      E.eval m t / M.eval m t = q → E.eval m t % M.eval m t = rem.eval m t →
      cont d q rem = true → P) : P := by
  unfold branchDivMod at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨hloB, hhiB⟩, hall⟩
  have hlo : qLo * M.eval m t ≤ E.eval m t := by
    have := alwaysGe0_sound hdom hloB
    rw [Aff2.eval_sub, Aff2.eval_scale] at this; omega
  have hhi : E.eval m t < (qHi + 1) * M.eval m t := by
    have := alwaysGe0_sound hdom hhiB
    rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale] at this; omega
  let q := E.eval m t / M.eval m t
  let r := E.eval m t % M.eval m t
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < M.eval m t := Int.emod_lt_of_pos _ hM
  have hdivmod : M.eval m t * q + r = E.eval m t := by
    dsimp only [q, r]
    have hdef := Int.emod_def (E.eval m t) (M.eval m t)
    omega
  have hqLo : qLo ≤ q := by
    by_cases hq : qLo ≤ q
    · exact hq
    · have hle : (q + 1) * M.eval m t ≤ qLo * M.eval m t :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.add_mul, Int.one_mul, Int.mul_comm q (M.eval m t)] at hle
      omega
  have hqHi : q ≤ qHi := by
    by_cases hq : q ≤ qHi
    · exact hq
    · have hle : (qHi + 1) * M.eval m t ≤ q * M.eval m t :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_comm q (M.eval m t)] at hle
      omega
  have hqmem : q ∈ intRange qLo qHi := mem_intRange hqLo hqHi
  have hqstep := hall q hqmem
  let rem := E.sub (M.scale q)
  have hrem_eq : rem.eval m t = r := by
    change (E.sub (M.scale (E.eval m t / M.eval m t))).eval m t = E.eval m t % M.eval m t
    rw [Aff2.eval_sub, Aff2.eval_scale, Int.mul_comm (E.eval m t / M.eval m t) (M.eval m t)]
    dsimp only [q, r] at hdivmod
    omega
  have hrem0 : 0 ≤ rem.eval m t := by omega
  apply branchAddGe0_sound hdom hrem0 hqstep
  intro d1 hd1 hstep2
  have hrem1 : 0 ≤ ((M.sub rem).addC (-1)).eval m t := by
    rw [Aff2.eval_addC, Aff2.eval_sub]; omega
  apply branchAddGe0_sound hd1 hrem1 hstep2
  intro d2 hd2 hc
  exact hk d2 q rem hd2 rfl hrem_eq.symm hc

/-! ### 5. Symbolic `fourthCorridorVInt` evaluator + soundness -/

theorem fourthCorridorVInt_bounds (k : Nat) (s i : Int) :
    1 ≤ fourthCorridorVInt k s i ∧ fourthCorridorVInt k s i ≤ 3 := by
  dsimp only [fourthCorridorVInt]
  repeat (first | (constructor <;> omega) | split)

def branchCorridorVBody (dom : List Aff2) (st : Option (Int × Int)) (kAff iAff : Aff2)
    (cont : List Aff2 → Int → Bool) (rho : Int) (pAff : Aff2) : Bool :=
  if rho == 0 then
    branchSign dom st (pAff.sub ((kAff.scale 4).addC 2))
      (fun d =>
        branchSign d st (pAff.sub ((kAff.scale 6).addC 1))
          (fun d =>
            branchSign d st (pAff.sub ((kAff.scale 8).addC 2))
              (fun d =>
                let thr := ((kAff.scale 12).addC 1).sub pAff
                branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1))
              (fun d => cont d 2))
          (fun d =>
            let thr := ((kAff.scale 12).addC 3).sub (pAff.scale 2)
            branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1)))
      (fun d => cont d 1)
  else if rho == 1 then
    branchSign dom st (pAff.sub (Aff2.const 1))
      (fun d =>
        branchSign d st (pAff.sub ((kAff.scale 2).addC 1))
          (fun d =>
            branchSign d st (pAff.sub ((kAff.scale 4).addC 1))
              (fun d =>
                branchSign d st (pAff.sub ((kAff.scale 6).addC 2))
                  (fun d =>
                    branchSign d st (pAff.sub ((kAff.scale 8).addC 2))
                      (fun d => cont d 1)
                      (fun d =>
                        let thr1 := ((kAff.scale 16).addC 2).sub (pAff.scale 2)
                        let thr2 := (kAff.scale 10).sub pAff
                        branchSign d st (iAff.sub thr1)
                          (fun d =>
                            branchSign d st (iAff.sub thr2)
                              (fun d => cont d 3) (fun d => cont d 2))
                          (fun d => cont d 1)))
                  (fun d => cont d 1))
              (fun d =>
                let thr := (kAff.scale 4).sub pAff
                branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1)))
          (fun d =>
            let thr := (kAff.scale 4).sub (pAff.scale 2)
            branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1)))
      (fun d => alwaysEq0 d st pAff && cont d 1)
  else
    branchSign dom st (pAff.sub ((kAff.scale 2).addC 1))
      (fun d =>
        branchSign d st (pAff.sub ((kAff.scale 4).addC 1))
          (fun d =>
            branchSign d st (pAff.sub ((kAff.scale 8).addC 1))
              (fun d =>
                branchSign d st (pAff.sub ((kAff.scale 8).addC 2))
                  (fun d =>
                    let thr := ((kAff.scale 20).addC 2).sub (pAff.scale 2)
                    branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1))
                  (fun d => cont d 1))
              (fun d =>
                let thr := (kAff.scale 8).sub pAff
                branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1)))
          (fun d =>
            let thr := (kAff.scale 8).sub (pAff.scale 2)
            branchSign d st (iAff.sub thr) (fun d => cont d 2) (fun d => cont d 1)))
      (fun d => cont d 1)

def branchCorridorV (dom : List Aff2) (st : Option (Int × Int)) (kAff sAff iAff : Aff2)
    (cont : List Aff2 → Int → Bool) : Bool :=
  match st with
  | some (ca, da) =>
    let sa := sAff.a + sAff.b * ca
    let sc := sAff.c + sAff.b * da
    if sa % 3 == 0 then
      let rho := sc % 3
      branchCorridorVBody dom st kAff iAff cont rho ⟨sa / 3, 0, (sc - rho) / 3⟩
    else false
  | none =>
    if sAff.a % 3 == 0 && sAff.b % 3 == 0 then
      let rho := sAff.c % 3
      branchCorridorVBody dom st kAff iAff cont rho ⟨sAff.a / 3, sAff.b / 3, (sAff.c - rho) / 3⟩
    else false

theorem branchCorridorV_sound {dom st kAff sAff iAff cont m t} {k : Nat} {P : Prop}
    (hdom : DomHolds dom st m t) (hk : kAff.eval m t = (k : Int))
    (h : branchCorridorV dom st kAff sAff iAff cont = true)
    (hcont : ∀ d v, DomHolds d st m t →
      fourthCorridorVInt k (sAff.eval m t) (iAff.eval m t) = v → cont d v = true → P) : P := by
  have hextract : ∀ rho pAff,
      (0 ≤ rho ∧ rho < 3 ∧ sAff.eval m t = 3 * pAff.eval m t + rho) →
      branchCorridorVBody dom st kAff iAff cont rho pAff = true → P := by
    intro rho pAff ⟨hr0, hr1, hsEq⟩ hbr
    unfold branchCorridorVBody at hbr
    have hdm := ediv_emod_of_eq (by omega : (0 : Int) < 3) hr0 hr1 hsEq
    have hpdiv : sAff.eval m t / 3 = pAff.eval m t := hdm.1
    have hrmod : sAff.eval m t % 3 = rho := hdm.2
    have hval : fourthCorridorVInt k (sAff.eval m t) (iAff.eval m t) =
        let p := pAff.eval m t
        let K : Int := (k : Int)
        let i := iAff.eval m t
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
          else if 20 * K + 2 - 2 * p ≤ i then 2 else 1 := by
      dsimp only [fourthCorridorVInt]
      rw [hpdiv, hrmod]
    by_cases hrho0 : rho = 0
    · simp only [hrho0, beq_self_eq_true, ↓reduceIte] at hbr hval
      apply branchSign_sound hdom hbr
      · intro d1 hd1 hge1 hb1
        rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge1
        apply branchSign_sound hd1 hb1
        · intro d2 hd2 hge2 hb2
          rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge2
          apply branchSign_sound hd2 hb2
          · intro d3 hd3 hge3 hb3
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge3
            apply branchSign_sound hd3 hb3
            · intro d4 hd4 hge4 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge4
              exact hcont d4 2 hd4 (by rw [hval]; split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))) hc
            · intro d4 hd4 hlt4 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt4
              exact hcont d4 1 hd4 (by rw [hval]; split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))) hc
          · intro d3 hd3 hlt3 hc
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt3
            exact hcont d3 2 hd3 (by rw [hval]; repeat (first | omega | split)) hc
        · intro d2 hd2 hlt2 hb2
          rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt2
          apply branchSign_sound hd2 hb2
          · intro d3 hd3 hge3 hc
            rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hge3
            exact hcont d3 2 hd3 (by rw [hval]; repeat (first | omega | split)) hc
          · intro d3 hd3 hlt3 hc
            rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hlt3
            exact hcont d3 1 hd3 (by rw [hval]; repeat (first | omega | split)) hc
      · intro d1 hd1 hlt1 hc
        rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt1
        exact hcont d1 1 hd1 (by rw [hval]; repeat (first | omega | split)) hc
    · have hne0 : (rho == 0) = false := beq_false_of_ne hrho0
      simp only [hne0, hrho0, Bool.false_eq_true, ↓reduceIte] at hbr hval
      by_cases hrho1 : rho = 1
      · simp only [hrho1, beq_self_eq_true, ↓reduceIte] at hbr hval
        apply branchSign_sound hdom hbr
        · intro d1 hd1 hge1 hb1
          rw [Aff2.eval_sub, Aff2.eval_const] at hge1
          apply branchSign_sound hd1 hb1
          · intro d2 hd2 hge2 hb2
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge2
            apply branchSign_sound hd2 hb2
            · intro d3 hd3 hge3 hb3
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge3
              apply branchSign_sound hd3 hb3
              · intro d4 hd4 hge4 hb4
                rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge4
                apply branchSign_sound hd4 hb4
                · intro d5 hd5 hge5 hc
                  rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge5
                  exact hcont d5 1 hd5 (by rw [hval]; repeat (first | omega | split)) hc
                · intro d5 hd5 hlt5 hb5
                  rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt5
                  apply branchSign_sound hd5 hb5
                  · intro d6 hd6 hge6 hb6
                    rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hge6
                    apply branchSign_sound hd6 hb6
                    · intro d7 hd7 hge7 hc
                      rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hge7
                      exact hcont d7 3 hd7 (by rw [hval]; repeat (first | omega | split)) hc
                    · intro d7 hd7 hlt7 hc
                      rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hlt7
                      exact hcont d7 2 hd7 (by rw [hval]; repeat (first | omega | split)) hc
                  · intro d6 hd6 hlt6 hc
                    rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hlt6
                    exact hcont d6 1 hd6 (by rw [hval]; repeat (first | omega | split)) hc
              · intro d4 hd4 hlt4 hc
                rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt4
                exact hcont d4 1 hd4 (by rw [hval]; repeat (first | omega | split)) hc
            · intro d3 hd3 hlt3 hb3
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt3
              apply branchSign_sound hd3 hb3
              · intro d4 hd4 hge4 hc
                rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hge4
                exact hcont d4 2 hd4 (by rw [hval]; repeat (first | omega | split)) hc
              · intro d4 hd4 hlt4 hc
                rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hlt4
                exact hcont d4 1 hd4 (by rw [hval]; repeat (first | omega | split)) hc
          · intro d2 hd2 hlt2 hb2
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt2
            apply branchSign_sound hd2 hb2
            · intro d3 hd3 hge3 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, hk] at hge3
              exact hcont d3 2 hd3 (by rw [hval]; repeat (first | omega | split)) hc
            · intro d3 hd3 hlt3 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, hk] at hlt3
              exact hcont d3 1 hd3 (by rw [hval]; repeat (first | omega | split)) hc
        · intro d1 hd1 hlt1 hc
          simp only [Bool.and_eq_true] at hc
          have hp0 : pAff.eval m t = 0 := alwaysEq0_sound hd1 hc.1
          exact hcont d1 1 hd1 (by rw [hval, hp0]; rfl) hc.2
      · have hne1 : (rho == 1) = false := beq_false_of_ne hrho1
        simp only [hne1, hrho1, Bool.false_eq_true, ↓reduceIte] at hbr hval
        apply branchSign_sound hdom hbr
        · intro d1 hd1 hge1 hb1
          rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge1
          apply branchSign_sound hd1 hb1
          · intro d2 hd2 hge2 hb2
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge2
            apply branchSign_sound hd2 hb2
            · intro d3 hd3 hge3 hb3
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge3
              apply branchSign_sound hd3 hb3
              · intro d4 hd4 hge4 hb4
                rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hge4
                apply branchSign_sound hd4 hb4
                · intro d5 hd5 hge5 hc
                  rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hge5
                  exact hcont d5 2 hd5 (by rw [hval]; repeat (first | omega | split)) hc
                · intro d5 hd5 hlt5 hc
                  rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_scale, hk] at hlt5
                  exact hcont d5 1 hd5 (by rw [hval]; repeat (first | omega | split)) hc
              · intro d4 hd4 hlt4 hc
                rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt4
                exact hcont d4 1 hd4 (by rw [hval]; repeat (first | omega | split)) hc
            · intro d3 hd3 hlt3 hb3
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt3
              apply branchSign_sound hd3 hb3
              · intro d4 hd4 hge4 hc
                rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hge4
                exact hcont d4 2 hd4 (by rw [hval]; repeat (first | omega | split)) hc
              · intro d4 hd4 hlt4 hc
                rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hk] at hlt4
                exact hcont d4 1 hd4 (by rw [hval]; repeat (first | omega | split)) hc
          · intro d2 hd2 hlt2 hb2
            rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt2
            apply branchSign_sound hd2 hb2
            · intro d3 hd3 hge3 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, hk] at hge3
              exact hcont d3 2 hd3 (by rw [hval]; repeat (first | omega | split)) hc
            · intro d3 hd3 hlt3 hc
              rw [Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, hk] at hlt3
              exact hcont d3 1 hd3 (by rw [hval]; repeat (first | omega | split)) hc
        · intro d1 hd1 hlt1 hc
          rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale, hk] at hlt1
          exact hcont d1 1 hd1 (by rw [hval]; repeat (first | omega | split)) hc
  unfold branchCorridorV at h
  cases st with
  | some p =>
    rcases p with ⟨ca, da⟩
    have ht : t = ca * m + da := hdom.2 (ca, da) rfl
    have heval : sAff.eval m t = (sAff.a + sAff.b * ca) * m + (sAff.c + sAff.b * da) := by
      simp only [Aff2.eval, ht, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    cases hsa : ((sAff.a + sAff.b * ca) % 3 == 0)
    · simp only [hsa, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [hsa, ↓reduceIte] at h
      have ha3 := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hsa)
      let rho := (sAff.c + sAff.b * da) % 3
      have hrho0 : 0 ≤ rho := Int.emod_nonneg _ (by omega)
      have hrho1 : rho < 3 := Int.emod_lt_of_pos _ (by omega)
      have hsc : (sAff.c + sAff.b * da - rho) % 3 = 0 := by
        have hdef := Int.emod_def (sAff.c + sAff.b * da) 3
        have : sAff.c + sAff.b * da - rho = 3 * ((sAff.c + sAff.b * da) / 3) := by omega
        rw [this, Int.mul_emod_right]
      have hsc3 := int_eq_mul_ediv_of_emod_zero hsc
      apply hextract rho ⟨(sAff.a + sAff.b * ca) / 3, 0, (sAff.c + sAff.b * da - rho) / 3⟩ _ h
      refine ⟨hrho0, hrho1, ?_⟩
      rw [heval]
      simp only [Aff2.eval, Int.zero_mul, Int.add_zero]
      rw [Int.mul_add, ← Int.mul_assoc, ← ha3, ← hsc3]; omega
  | none =>
    cases hsab : (sAff.a % 3 == 0 && sAff.b % 3 == 0)
    · simp only [hsab, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [hsab, ↓reduceIte] at h
      have ⟨ha0, hb0⟩ := Bool.and_eq_true_iff.mp hsab
      have ha3 := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp ha0)
      have hb3 := int_eq_mul_ediv_of_emod_zero (beq_iff_eq.mp hb0)
      let rho := sAff.c % 3
      have hrho0 : 0 ≤ rho := Int.emod_nonneg _ (by omega)
      have hrho1 : rho < 3 := Int.emod_lt_of_pos _ (by omega)
      have hsc : (sAff.c - rho) % 3 = 0 := by
        have hdef := Int.emod_def sAff.c 3
        have : sAff.c - rho = 3 * (sAff.c / 3) := by omega
        rw [this, Int.mul_emod_right]
      have hsc3 := int_eq_mul_ediv_of_emod_zero hsc
      apply hextract rho ⟨sAff.a / 3, sAff.b / 3, (sAff.c - rho) / 3⟩ _ h
      refine ⟨hrho0, hrho1, ?_⟩
      simp only [Aff2.eval, Int.mul_add, ← Int.mul_assoc, ← ha3, ← hb3, ← hsc3]; omega

end SelfBanningRowsOpeningRunDeparture
