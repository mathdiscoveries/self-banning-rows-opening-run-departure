/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.TwelveKReflect

/-!
# Symbolic Hit, Gap, Group & Regime Chain Soundness (`TwelveKChecker`)

Builds on `TwelveKReflect` to provide `checkLowerSym`, `checkNoHits`, `checkGroupFamily`,
`checkRegime`, `checkRegimeLinks`, `checkRegimeChain`, and `checkTerminalR`, together with
their complete pure-kernel soundness theorem `merge_of_chain_and_terminal` proving
unconditional backward-chain merger on `occ4Cf (2*m + parity)` for all `m ≥ m0`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### 1. Basic `Int` modulo / `occ4Cf` existence helpers -/

theorem int_emod_sub_eq (a b m : Int) : (a - b) % m = (a % m - b) % m := by
  have hdef := Int.emod_def a m
  have heq : a - b = (a % m - b) + m * (a / m) := by omega
  rw [heq, emod_add_mul_left]

theorem int_mod_two_eq_zero_of_mul {x q : Int} (h : x = 2 * q) : x % 2 = 0 := by
  rw [h, Int.mul_emod_right]

theorem int_mod_two_ne_zero_of_forall {x : Int} (h : ∀ q : Int, x ≠ 2 * q) : x % 2 ≠ 0 := by
  intro hz
  exact h (x / 2) (int_eq_mul_ediv_of_emod_zero hz)

theorem exists_open_le_occ4Cf (k : Nat) (hk : 1 ≤ k) (y : Int) :
    ∃ b0 : Int, b0 ≤ y ∧ occ4Cf k b0 = false := by
  let m : Int := 12 * (k : Int) + 1
  have hm : 0 < m := by omega
  let q : Int := y / m - 1
  let r2 : Int := 1 + q % m
  let i3 := q % (6 * (k : Int) + 1)
  let b3 := (q / (6 * (k : Int) + 1)) % m
  let r3 : Int := 1 + 2 * i3 + (if b3 % 2 = 0 ∧ b3 ≤ 2 * i3 then 1 else 0)
  let i4 := q % (4 * (k : Int) + 1)
  let r4 : Int := 3 * i4 + fourthCorridorVInt k (-(q / (4 * (k : Int) + 1))) i4
  have hex : ∃ r : Int, 1 ≤ r ∧ r ≤ 4 ∧ r ≠ r2 ∧ r ≠ r3 ∧ r ≠ r4 := by
    by_cases h1 : (1 : Int) ≠ r2 ∧ (1 : Int) ≠ r3 ∧ (1 : Int) ≠ r4
    · exact ⟨1, by omega, by omega, h1⟩
    · by_cases h2 : (2 : Int) ≠ r2 ∧ (2 : Int) ≠ r3 ∧ (2 : Int) ≠ r4
      · exact ⟨2, by omega, by omega, h2⟩
      · by_cases h3 : (3 : Int) ≠ r2 ∧ (3 : Int) ≠ r3 ∧ (3 : Int) ≠ r4
        · exact ⟨3, by omega, by omega, h3⟩
        · exact ⟨4, by omega, by omega, by omega⟩
  rcases hex with ⟨r, hr1, hr4, hne2, hne3, hne4⟩
  refine ⟨m * q + r, ?_, ?_⟩
  · have hdef := Int.emod_def y m
    have hy0 : 0 ≤ y % m := Int.emod_nonneg y (by omega)
    have hmq : m * q = m * (y / m) - m := by
      dsimp only [q]; rw [Int.mul_sub, Int.mul_one]
    omega
  · have hdm := ediv_emod_of_eq hm (by omega) (by omega) (rfl : m * q + r = m * q + r)
    exact occ4Cf_eq_false_of_ne hdm.1 hdm.2 (by omega) hne2 (fun h => hne3 h.2) (fun h => hne4 h.2)

theorem exists_bStep12_occ4Cf (k : Nat) (hk : 1 ≤ k) (E t : Int) :
    ∃ b : Int, IsBStep12 (occ4Cf k) E t b := by
  rcases exists_open_le_occ4Cf k hk (t - E) with ⟨b0, hb0le, hb0open⟩
  have haux : ∀ d : Nat, ∀ y : Int, y - (d : Int) ≤ b0 → b0 ≤ y →
      ∃ b : Int, occ4Cf k b = false ∧ b ≤ y ∧ ∀ x : Int, b < x → x ≤ y → occ4Cf k x = true := by
    intro d
    induction d with
    | zero =>
      intro y h1 h2
      have heq : y = b0 := by omega
      subst heq
      exact ⟨y, hb0open, Int.le_refl _, fun x hx1 hx2 => by omega⟩
    | succ d ih =>
      intro y h1 h2
      cases hy : occ4Cf k y
      · exact ⟨y, hy, Int.le_refl _, fun x hx1 hx2 => by omega⟩
      · have hlt : b0 ≤ y - 1 := by
          by_cases heq : b0 = y
          · subst heq; rw [hb0open] at hy; cases hy
          · omega
        rcases ih (y - 1) (by omega) hlt with ⟨b, hbopen, hble, hbmax⟩
        refine ⟨b, hbopen, by omega, fun x hx1 hx2 => ?_⟩
        by_cases hxy : x = y
        · subst hxy; exact hy
        · exact hbmax x hx1 (by omega)
  exact haux (t - E - b0).toNat (t - E) (by omega) hb0le

theorem exists_bIter12_occ4Cf (k : Nat) (hk : 1 ≤ k) (E : Int) (steps : Nat) (t0 : Int) :
    ∃ t1 : Int, IsBIter12 (occ4Cf k) E steps t0 t1 := by
  induction steps with
  | zero => exact ⟨t0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨tprev, hprev⟩
    rcases exists_bStep12_occ4Cf k hk E tprev with ⟨tnext, hstep⟩
    exact ⟨tnext, tprev, hprev, hstep⟩

theorem bIter12_mono {occ : Int → Bool} {E : Int} {n : Nat} {t0 t0' t1 t1' : Int}
    (hle : t0 ≤ t0') (h1 : IsBIter12 occ E n t0 t1) (h2 : IsBIter12 occ E n t0' t1') :
    t1 ≤ t1' := by
  induction n generalizing t1 t1' with
  | zero =>
    simp only [IsBIter12] at h1 h2; omega
  | succ n ih =>
    rcases h1 with ⟨p1, hp1, hs1⟩
    rcases h2 with ⟨p2, hp2, hs2⟩
    exact bStep12_mono (ih hp1 hp2) hs1 hs2

theorem upper_envelope_iter (k : Nat) (hk : 3 ≤ k) (G : Nat) {t_end : Int}
    (h : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (G * (3 * k)) 4 t_end) :
    t_end ≤ -((G : Int) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + 4 := by
  induction G generalizing t_end with
  | zero =>
    simp only [Nat.zero_mul, IsBIter12] at h
    subst h; simp
  | succ G ih =>
    have hsplit : (G + 1) * (3 * k) = G * (3 * k) + 3 * k := by rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit] at h
    have hdecomp : ∀ (a b : Nat) {s0 s2 : Int},
        IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (a + b) s0 s2 →
        ∃ s1 : Int, IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) a s0 s1 ∧
          IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) b s1 s2 := by
      intro a b
      induction b with
      | zero => intro s0 s2 h'; exact ⟨s2, by simpa using h', rfl⟩
      | succ b ihb =>
        intro s0 s2 h'
        have hidx : a + (b + 1) = (a + b) + 1 := by omega
        rw [hidx] at h'
        rcases h' with ⟨sprev, hprev, hst⟩
        rcases ihb hprev with ⟨s1, ha, hb⟩
        exact ⟨s1, ha, sprev, hb, hst⟩
    rcases hdecomp (G * (3 * k)) (3 * k) h with ⟨s1, hs1, hs2⟩
    have hle1 := ih hs1
    let QG : Int := -((G : Int) * (3 * (k : Int) + 1))
    rcases exists_bIter12_occ4Cf k (by omega) (12 * (k : Int) + 5) (3 * k)
        (QG * (12 * (k : Int) + 1) + 4) with ⟨u2, hu2⟩
    have hle2 := bIter12_mono hle1 hs2 hu2
    have htop := upper_envelope_step k hk QG hu2
    have hQnext : QG - (3 * (k : Int) + 1) = -(((G + 1 : Nat) : Int) * (3 * (k : Int) + 1)) := by
      dsimp only [QG]
      have hG : ((G + 1 : Nat) : Int) = (G : Int) + 1 := by omega
      rw [hG, Int.add_mul, Int.one_mul]; omega
    rw [hQnext] at htop
    omega

/-! ### 2. `checkLowerSym` and soundness -/

def checkLowerS4 (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp qPos : Int) (jAff rAff : Aff2) (expectedLabel : Nat) : Bool :=
  let kAff : Aff2 := ⟨2, 0, (parity : Int)⟩
  let cAff := kAff.scale 4
  let c1 := cAff.addC 1
  let d1 := (kAff.scale 3).addC 1
  let tAff := Aff2.tVar
  let qModC1Raw := ((tAff.neg.sub (d1.scale rGrp)).sub jAff).addC qPos
  branchDivMod dom st qModC1Raw c1 (-6) 0 fun d4 qcShift i4 =>
    branchSign d4 st (i4.sub cAff)
      (fun _ => expectedLabel == 0)
      (fun d4i =>
        if expectedLabel == 0 &&
           (alwaysLt0 d4i st (rAff.sub ((i4.scale 3).addC 1)) ||
            alwaysGt0 d4i st (rAff.sub ((i4.scale 3).addC 3))) then true
        else
          let sAff := (tAff.scale 3).addC (-qcShift)
          branchCorridorV d4i st kAff sAff i4 fun d4v vVal =>
            let diff4 := rAff.sub ((i4.scale 3).addC vVal)
            if expectedLabel == 4 then alwaysEq0 d4v st diff4
            else if expectedLabel == 0 then alwaysNe0 d4v st diff4
            else false)

def checkLowerSym (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp : Int) (jAff posAff : Aff2) (expectedLabel : Nat) : Bool :=
  let kAff : Aff2 := ⟨2, 0, (parity : Int)⟩
  let mLen := (kAff.scale 12).addC 1
  let hAff := kAff.scale 6
  let h1 := hAff.addC 1
  let d1 := (kAff.scale 3).addC 1
  let tAff := Aff2.tVar
  branchDivMod dom st posAff mLen (-2) 0 fun d1Sub qPos rAff =>
    if expectedLabel == 1 then alwaysEq0 d1Sub st rAff
    else alwaysNe0 d1Sub st rAff &&
      let qModMRaw := (((tAff.scale (-3)).sub (d1.scale rGrp)).sub jAff).addC qPos
      branchDivMod d1Sub st qModMRaw mLen (-4) 0 fun d2Sub _ uq =>
        if expectedLabel == 2 then alwaysEq0 d2Sub st (rAff.sub (uq.addC 1))
        else alwaysNe0 d2Sub st (rAff.sub (uq.addC 1)) &&
          let qModH1Raw := (((tAff.scale (-2)).sub (d1.scale rGrp)).sub jAff).addC qPos
          branchDivMod d2Sub st qModH1Raw h1 (-6) 0 fun d3Sub qhShift i3 =>
            let bRaw := (tAff.scale (-2)).addC qhShift
            branchDivMod d3Sub st bRaw mLen (-3) 0 fun d3bSub _ bVal =>
              branchSign d3bSub st (i3.sub hAff)
                (fun d3i =>
                  if expectedLabel == 3 then false
                  else checkLowerS4 d3i st parity rGrp qPos jAff rAff expectedLabel)
                (fun d3i =>
                  if expectedLabel != 3 &&
                     alwaysNe0 d3i st (rAff.sub ((i3.scale 2).addC 1)) &&
                     alwaysNe0 d3i st (rAff.sub ((i3.scale 2).addC 2)) then
                    checkLowerS4 d3i st parity rGrp qPos jAff rAff expectedLabel
                  else
                    let afterS3 (d3c : List Aff2) (delta : Int) : Bool :=
                      let diff3 := rAff.sub ((i3.scale 2).addC (1 + delta))
                      if expectedLabel == 3 then alwaysEq0 d3c st diff3
                      else alwaysNe0 d3c st diff3 &&
                        checkLowerS4 d3c st parity rGrp qPos jAff rAff expectedLabel
                    match exactDivConst st bVal 2 with
                    | .always _ =>
                      branchSign d3i st ((i3.scale 2).sub bVal)
                        (fun d3c => afterS3 d3c 1)
                        (fun d3c => afterS3 d3c 0)
                    | .never => afterS3 d3i 0
                    | .maybe => false)

theorem checkLowerSym_sound {dom st parity rGrp jAff posAff expectedLabel} {m : Nat} {t : Int}
    (hdom : DomHolds dom st (m : Int) t)
    (hcheck : checkLowerSym dom st parity rGrp jAff posAff expectedLabel = true) :
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    let x := (Q - jAff.eval (m : Int) t) * (12 * (k : Int) + 1) + posAff.eval (m : Int) t
    occ4Cf k x = (expectedLabel != 0) := by
  dsimp only
  let k : Nat := 2 * m + parity
  let M : Int := 12 * (k : Int) + 1
  let H : Int := 6 * (k : Int)
  let H1 : Int := 6 * (k : Int) + 1
  let C : Int := 4 * (k : Int)
  let C1 : Int := 4 * (k : Int) + 1
  let D1 : Int := 3 * (k : Int) + 1
  let Q : Int := -(4 * t + rGrp) * D1
  let x : Int := (Q - jAff.eval (m : Int) t) * M + posAff.eval (m : Int) t
  change occ4Cf k x = (expectedLabel != 0)
  have hkEv : (⟨2, 0, (parity : Int)⟩ : Aff2).eval (m : Int) t = (k : Int) := by
    simp only [Aff2.eval, k]; omega
  have hmEv : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 12).addC 1).eval (m : Int) t = M := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hhEv : ((⟨2, 0, (parity : Int)⟩ : Aff2).scale 6).eval (m : Int) t = H := by
    rw [Aff2.eval_scale, hkEv]
  have hh1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 6).addC 1).eval (m : Int) t = H1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hcEv : ((⟨2, 0, (parity : Int)⟩ : Aff2).scale 4).eval (m : Int) t = C := by
    rw [Aff2.eval_scale, hkEv]
  have hc1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 4).addC 1).eval (m : Int) t = C1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hd1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).eval (m : Int) t = D1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  unfold checkLowerSym at hcheck
  apply branchDivMod_sound hdom (by rw [hmEv]; omega) hcheck
  intro d1Sub qPos rAff hd1 hqPos hrAff hc1
  rw [hmEv] at hqPos hrAff
  have hxdiv : x / M = Q - jAff.eval (m : Int) t + qPos := by
    dsimp only [x]
    rw [Int.add_comm, Int.mul_comm (Q - jAff.eval (m : Int) t) M, ediv_add_mul_left (by omega), hqPos]
    omega
  have hxmod : x % M = rAff.eval (m : Int) t := by
    dsimp only [x]
    rw [Int.add_comm, Int.mul_comm (Q - jAff.eval (m : Int) t) M, emod_add_mul_left, hrAff]
  let q := Q - jAff.eval (m : Int) t + qPos
  let r := rAff.eval (m : Int) t
  by_cases he1 : expectedLabel = 1
  · subst he1
    simp only [beq_self_eq_true, ↓reduceIte] at hc1
    have hr0 : rAff.eval (m : Int) t = 0 := alwaysEq0_sound hd1 hc1
    exact occ4Cf_eq_true_of_s1 (by rw [hxmod, hr0])
  · have hb1 : (expectedLabel == 1) = false := beq_false_of_ne he1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc1
    have hrne0 : r ≠ 0 := alwaysNe0_sound hd1 hc1.1
    apply branchDivMod_sound hd1 (by rw [hmEv]; omega) hc1.2
    intro d2Sub _ uq hd2 _ huq hc2
    rw [hmEv] at huq
    have hqModM : q % M = uq.eval (m : Int) t := by
      have hqm := Q_emod_m k t rGrp (-jAff.eval (m : Int) t + qPos)
      have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos) = q := by
        dsimp only [q, Q, D1]; omega
      have hrhs : (-3 * t - rGrp * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos)) =
          ((((Aff2.tVar.scale (-3)).sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).sub jAff).addC qPos).eval (m : Int) t := by
        rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_tVar,
          Aff2.eval_scale, hd1Ev]; dsimp only [D1]; omega
      rw [← hlhs, hqm, hrhs, huq]
    by_cases he2 : expectedLabel = 2
    · subst he2
      simp only [beq_self_eq_true, ↓reduceIte] at hc2
      have hr2 : r = 1 + q % M := by
        have := alwaysEq0_sound hd2 hc2
        rw [Aff2.eval_sub, Aff2.eval_addC] at this
        rw [hqModM]; omega
      exact occ4Cf_eq_true_of_s2 hxdiv hxmod hr2
    · have hb2 : (expectedLabel == 2) = false := beq_false_of_ne he2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc2
      have hrne2 : r ≠ 1 + q % M := by
        have := alwaysNe0_sound hd2 hc2.1
        rw [Aff2.eval_sub, Aff2.eval_addC] at this
        rw [hqModM]; omega
      -- Shared S4 checker soundness lemma
      have hS4_sound : ∀ d3i, DomHolds d3i st (m : Int) t →
          ¬ (q % H1 < H ∧ r = 1 + 2 * (q % H1) +
            (if ((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1) then 1 else 0)) →
          checkLowerS4 d3i st parity rGrp qPos jAff rAff expectedLabel = true →
          occ4Cf k x = (expectedLabel != 0) := by
        intro d3i hd3i hnot3 hc4
        unfold checkLowerS4 at hc4
        apply branchDivMod_sound hd3i (by rw [hc1Ev]; omega) hc4
        intro d4 qcShift i4 hd4 hqc hi4 hc4b
        rw [hc1Ev] at hqc hi4
        have hqcPair := Q_ediv_emod_c1 k t rGrp (-jAff.eval (m : Int) t + qPos)
        have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos) = q := by
          dsimp only [q, Q, D1]; omega
        have hrhs : (-t - rGrp * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos)) =
            (((Aff2.tVar.neg.sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).sub jAff).addC qPos).eval (m : Int) t := by
          rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_neg, Aff2.eval_tVar,
            Aff2.eval_scale, hd1Ev]; dsimp only [D1]; omega
        rw [hlhs, hrhs] at hqcPair
        have hqModC1 : q % C1 = i4.eval (m : Int) t := by rw [hqcPair.1, hi4]
        have hqDivC1 : -(q / C1) = 3 * t - qcShift := by rw [hqcPair.2, hqc]
        apply branchSign_sound hd4 hc4b
        · intro _ _ hge hc0
          rw [Aff2.eval_sub, hcEv] at hge
          have he0 : expectedLabel = 0 := beq_iff_eq.mp hc0
          subst he0
          exact occ4Cf_eq_false_of_ne hxdiv hxmod hrne0 hrne2 hnot3 (fun h => by rw [hqModC1] at h; omega)
        · intro d4i hd4i hlt hc4c
          rw [Aff2.eval_sub, hcEv] at hlt
          cases hfast : (expectedLabel == 0 &&
              (alwaysLt0 d4i st (rAff.sub ((i4.scale 3).addC 1)) ||
               alwaysGt0 d4i st (rAff.sub ((i4.scale 3).addC 3))))
          · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hc4c
            apply branchCorridorV_sound hd4i hkEv hc4c
            intro d4v vVal hd4v hvAct hc4d
            have hsEv : ((Aff2.tVar.scale 3).addC (-qcShift)).eval (m : Int) t = -(q / C1) := by
              rw [Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_tVar, hqDivC1]; omega
            rw [hsEv] at hvAct
            by_cases he4 : expectedLabel = 4
            · subst he4
              simp only [beq_self_eq_true, ↓reduceIte] at hc4d
              have hr4 := alwaysEq0_sound hd4v hc4d
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at hr4
              exact occ4Cf_eq_true_of_s4 hxdiv hxmod ⟨by rw [hqModC1]; omega, by rw [hqModC1, hvAct]; omega⟩
            · have hb4 : (expectedLabel == 4) = false := beq_false_of_ne he4
              simp only [hb4, Bool.false_eq_true, ↓reduceIte] at hc4d
              by_cases he0 : expectedLabel = 0
              · subst he0
                simp only [beq_self_eq_true, ↓reduceIte] at hc4d
                have hne4 := alwaysNe0_sound hd4v hc4d
                rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at hne4
                exact occ4Cf_eq_false_of_ne hxdiv hxmod hrne0 hrne2 hnot3
                  (fun h => by rw [hqModC1, hvAct] at h; omega)
              · have hb0 : (expectedLabel == 0) = false := beq_false_of_ne he0
                simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hc4d
          · have ⟨he0b, hband⟩ := Bool.and_eq_true_iff.mp hfast
            have he0 : expectedLabel = 0 := beq_iff_eq.mp he0b
            subst he0
            have hvb := fourthCorridorVInt_bounds k (-(q / C1)) (i4.eval (m : Int) t)
            apply occ4Cf_eq_false_of_ne hxdiv hxmod hrne0 hrne2 hnot3
            intro ⟨_, hreq⟩
            rw [hqModC1] at hreq
            rcases Bool.or_eq_true_iff.mp hband with hlo | hhi
            · have := alwaysLt0_sound hd4i hlo
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at this; dsimp only [q, C1, r] at hvb hreq; omega
            · have := alwaysGt0_sound hd4i hhi
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at this; dsimp only [q, C1, r] at hvb hreq; omega
      -- Now peel off S3
      apply branchDivMod_sound hd2 (by rw [hh1Ev]; omega) hc2.2
      intro d3Sub qhShift i3 hd3 hqh hi3 hc3
      rw [hh1Ev] at hqh hi3
      have hqhPair := Q_ediv_emod_h1 k t rGrp (-jAff.eval (m : Int) t + qPos)
      have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos) = q := by
        dsimp only [q, Q, D1]; omega
      have hrhs : (-2 * t - rGrp * (3 * (k : Int) + 1) + (-jAff.eval (m : Int) t + qPos)) =
          ((((Aff2.tVar.scale (-2)).sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).sub jAff).addC qPos).eval (m : Int) t := by
        rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_tVar,
          Aff2.eval_scale, hd1Ev]; dsimp only [D1]; omega
      rw [hlhs, hrhs] at hqhPair
      have hqModH1 : q % H1 = i3.eval (m : Int) t := by rw [hqhPair.1, hi3]
      have hqDivH1 : q / H1 = -2 * t + qhShift := by rw [hqhPair.2, hqh]
      apply branchDivMod_sound hd3 (by rw [hmEv]; omega) hc3
      intro d3bSub _ bVal hd3b _ hbVal hc3b
      rw [hmEv] at hbVal
      have hbMod : (q / H1) % M = bVal.eval (m : Int) t := by
        have hbEv : ((Aff2.tVar.scale (-2)).addC qhShift).eval (m : Int) t = q / H1 := by
          rw [Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_tVar, hqDivH1]
        rw [← hbEv, hbVal]
      apply branchSign_sound hd3b hc3b
      · intro d3i hd3i hge hc3c
        rw [Aff2.eval_sub, hhEv] at hge
        by_cases he3 : expectedLabel = 3
        · subst he3; simp at hc3c
        · have hb3 : (expectedLabel == 3) = false := beq_false_of_ne he3
          simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hc3c
          exact hS4_sound d3i hd3i (fun h => by rw [hqModH1] at h; omega) hc3c
      · intro d3i hd3i hlt hc3c
        rw [Aff2.eval_sub, hhEv] at hlt
        split at hc3c
        · rename_i hfast3
          have hne1 := alwaysNe0_sound hd3i hfast3.1.2
          have hne2 := alwaysNe0_sound hd3i hfast3.2
          rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at hne1 hne2
          refine hS4_sound d3i hd3i ?_ hc3c
          intro ⟨_, hreq⟩
          rw [hqModH1] at hreq
          split at hreq <;> omega
        · have hafter : ∀ d3c delta, DomHolds d3c st (m : Int) t →
              (if ((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1) then (1 : Int) else 0) = delta →
              (if expectedLabel == 3 then alwaysEq0 d3c st (rAff.sub ((i3.scale 2).addC (1 + delta)))
               else alwaysNe0 d3c st (rAff.sub ((i3.scale 2).addC (1 + delta))) &&
                 checkLowerS4 d3c st parity rGrp qPos jAff rAff expectedLabel) = true →
              occ4Cf k x = (expectedLabel != 0) := by
            intro d3c delta hd3c hdelta hc3d
            by_cases he3 : expectedLabel = 3
            · subst he3
              simp only [beq_self_eq_true, ↓reduceIte] at hc3d
              have heq3 := alwaysEq0_sound hd3c hc3d
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at heq3
              exact occ4Cf_eq_true_of_s3 hxdiv hxmod ⟨by rw [hqModH1]; omega, by rw [hdelta, hqModH1]; omega⟩
            · have hb3 : (expectedLabel == 3) = false := beq_false_of_ne he3
              simp only [hb3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc3d
              have hne3 := alwaysNe0_sound hd3c hc3d.1
              rw [Aff2.eval_sub, Aff2.eval_addC, Aff2.eval_scale] at hne3
              exact hS4_sound d3c hd3c (fun h => by rw [hdelta, hqModH1] at h; omega) hc3d.2
          cases hdiv2 : exactDivConst st bVal 2 with
          | always q2 =>
            simp only [hdiv2] at hc3c
            have hbeven : ((q / H1) % M) % 2 = 0 := by
              rw [hbMod]; exact int_mod_two_eq_zero_of_mul (exactDivConst_always_sound hd3i hdiv2)
            apply branchSign_sound hd3i hc3c
            · intro d3c hd3c hge hc3d
              rw [Aff2.eval_sub, Aff2.eval_scale] at hge
              have hc : ((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1) :=
                ⟨hbeven, by rw [hbMod, hqModH1]; omega⟩
              exact hafter d3c 1 hd3c (by simp only [hc.1, hc.2, and_self, ↓reduceIte]) hc3d
            · intro d3c hd3c hlt hc3d
              rw [Aff2.eval_sub, Aff2.eval_scale] at hlt
              have hnc : ¬ (((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1)) :=
                fun h => by rw [hbMod, hqModH1] at h; omega
              exact hafter d3c 0 hd3c (by simp only [hnc, ↓reduceIte]) hc3d
          | never =>
            simp only [hdiv2] at hc3c
            have hbodd : ((q / H1) % M) % 2 ≠ 0 := by
              rw [hbMod]; exact int_mod_two_ne_zero_of_forall (exactDivConst_never_sound hd3i hdiv2)
            have hnc : ¬ (((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1)) := fun h => hbodd h.1
            exact hafter d3i 0 hd3i (by simp only [hnc, ↓reduceIte]) hc3c
          | maybe =>
            simp only [hdiv2] at hc3c; cases hc3c

/-! ### 3. `checkNoHits` and soundness -/

def checkNoHitsW (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp offInt : Int) (loAff hiAff : Aff2) (w : Int) : Bool :=
  let kAff : Aff2 := ⟨2, 0, (parity : Int)⟩
  let mLen := (kAff.scale 12).addC 1
  let hAff := kAff.scale 6
  let h1 := hAff.addC 1
  let cAff := kAff.scale 4
  let c1 := cAff.addC 1
  let d1 := (kAff.scale 3).addC 1
  let tAff := Aff2.tVar
  let aVal := (mLen.scale w).addC offInt
  if alwaysGt0 dom st ((loAff.scale 4).sub aVal) ||
     alwaysLt0 dom st ((hiAff.scale 4).sub ((aVal.sub mLen).addC 1)) then true
  else
    let ok1 : Bool :=
      match exactDivConst st aVal 4 with
      | .always j1 => alwaysLt0 dom st (j1.sub loAff) || alwaysGt0 dom st (j1.sub hiAff)
      | .never => true
      | .maybe => false
    let uRaw := ((tAff.scale (-3)).sub (d1.scale rGrp)).addC (-w)
    let ok2 : Bool :=
      branchDivMod dom st uRaw mLen (-4) 0 fun du _ uAff =>
        ([0, 1] : List Int).all fun wrap =>
          let num2 := ((aVal.sub uAff).sub (mLen.scale wrap)).addC (-1)
          branchAddGe0 du st (num2.sub (loAff.scale 3)) fun d =>
          branchAddGe0 d st ((hiAff.scale 3).sub num2) fun d =>
          let r2_3 := (aVal.scale 3).sub (num2.scale 4)
          branchAddGe0 d st r2_3 fun d =>
          branchAddGe0 d st (((mLen.scale 3).sub r2_3).addC (-1)) fun d =>
          let q2c := ((uAff.scale 3).add (mLen.scale (3 * wrap))).sub num2
          branchAddGe0 d st q2c fun d =>
          branchAddGe0 d st ((((mLen.addC (-1)).scale 3).sub q2c).addC (-1)) fun _ =>
          exactDivConst st num2 3 == .never
    let xRaw := ((tAff.scale (-2)).sub (d1.scale rGrp)).addC (-w)
    let ok3 : Bool :=
      branchDivMod dom st xRaw h1 (-6) 0 fun dx qhShift xAff =>
      let bOrigRaw := (tAff.scale (-2)).addC qhShift
      branchDivMod dx st bOrigRaw mLen (-3) 0 fun dxb _ bOrig =>
        ([0, 1] : List Int).all fun wrap =>
          branchDivMod dxb st (bOrig.addC (-wrap)) mLen (-1) 0 fun dxb2 _ bq =>
            ([0, 1] : List Int).all fun delta =>
              let xw := xAff.add (h1.scale wrap)
              let num3 := (aVal.sub (xw.scale 2)).addC (-1 - delta)
              branchAddGe0 dxb2 st (num3.sub (loAff.scale 2)) fun d =>
              branchAddGe0 d st ((hiAff.scale 2).sub num3) fun d =>
              let r3_2 := (aVal.scale 2).sub (num3.scale 4)
              branchAddGe0 d st r3_2 fun d =>
              branchAddGe0 d st (((mLen.scale 2).sub r3_2).addC (-1)) fun d =>
              let twoI3 := (xw.scale 2).sub num3
              branchAddGe0 d st twoI3 fun d =>
              branchAddGe0 d st (((hAff.scale 2).sub twoI3).addC (-1)) fun d =>
              match exactDivConst st num3 2 with
              | .never => true
              | _ =>
                match exactDivConst st bq 2 with
                | .never => delta == 1
                | .always _ =>
                  if delta == 1 then isUnsat ((twoI3.sub bq) :: d) st
                  else isUnsat (((bq.sub twoI3).addC (-1)) :: d) st
                | .maybe => false
    let yRaw := (tAff.neg.sub (d1.scale rGrp)).addC (-w)
    let ok4 : Bool :=
      branchDivMod dom st yRaw c1 (-6) 0 fun dy qcShift yAff =>
        let sOrig := (tAff.scale 3).addC (-qcShift)
        ([0, 1] : List Int).all fun wrap =>
          let sq := sOrig.addC wrap
          let yw := yAff.add (c1.scale wrap)
          ([1, 2, 3] : List Int).all fun v =>
            let j4 := (aVal.sub (yw.scale 3)).addC (-v)
            branchAddGe0 dy st (j4.sub loAff) fun d =>
            branchAddGe0 d st (hiAff.sub j4) fun d =>
            let r4 := aVal.sub (j4.scale 4)
            branchAddGe0 d st r4 fun d =>
            branchAddGe0 d st ((mLen.sub r4).addC (-1)) fun d =>
            let i4 := yw.sub j4
            branchAddGe0 d st i4 fun d =>
            branchAddGe0 d st ((cAff.sub i4).addC (-1)) fun d =>
            branchCorridorV d st kAff sq i4 fun _ vAct => vAct != v
    ok1 && ok2 && ok3 && ok4

def checkNoHits (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp offInt : Int) (loAff hiAff : Aff2) : Bool :=
  branchAddGe0 dom st (hiAff.sub loAff) fun d =>
    ([0, 1, 2] : List Int).all fun w =>
      checkNoHitsW d st parity rGrp offInt loAff hiAff w

theorem checkNoHitsW_sound {dom st parity rGrp offInt loAff hiAff w} {m : Nat} {t : Int} {j : Nat}
    (hdom : DomHolds dom st (m : Int) t)
    (hj1 : loAff.eval (m : Int) t ≤ (j : Int)) (hj2 : (j : Int) ≤ hiAff.eval (m : Int) t)
    (hj3k : j ≤ 3 * (2 * m + parity))
    (hr0 : 0 ≤ offInt + w * (12 * ((2 * m + parity : Nat) : Int) + 1) - 4 * (j : Int))
    (hr1 : offInt + w * (12 * ((2 * m + parity : Nat) : Int) + 1) - 4 * (j : Int) <
      12 * ((2 * m + parity : Nat) : Int) + 1)
    (hcheck : checkNoHitsW dom st parity rGrp offInt loAff hiAff w = true) :
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    occ4Cf k (stepPos12 k Q j offInt) = false := by
  dsimp only
  let k : Nat := 2 * m + parity
  let M : Int := 12 * (k : Int) + 1
  let H : Int := 6 * (k : Int)
  let H1 : Int := 6 * (k : Int) + 1
  let C : Int := 4 * (k : Int)
  let C1 : Int := 4 * (k : Int) + 1
  let D1 : Int := 3 * (k : Int) + 1
  let Q : Int := -(4 * t + rGrp) * D1
  have hkEv : (⟨2, 0, (parity : Int)⟩ : Aff2).eval (m : Int) t = (k : Int) := by
    simp only [Aff2.eval, k]; omega
  have hmEv : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 12).addC 1).eval (m : Int) t = M := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hhEv : ((⟨2, 0, (parity : Int)⟩ : Aff2).scale 6).eval (m : Int) t = H := by
    rw [Aff2.eval_scale, hkEv]
  have hh1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 6).addC 1).eval (m : Int) t = H1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hcEv : ((⟨2, 0, (parity : Int)⟩ : Aff2).scale 4).eval (m : Int) t = C := by
    rw [Aff2.eval_scale, hkEv]
  have hc1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 4).addC 1).eval (m : Int) t = C1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  have hd1Ev : (((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).eval (m : Int) t = D1 := by
    rw [Aff2.eval_addC, Aff2.eval_scale, hkEv]
  let aVal := ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 12).addC 1).scale w).addC offInt
  have haEv : aVal.eval (m : Int) t = w * M + offInt := by
    dsimp only [aVal]; rw [Aff2.eval_addC, Aff2.eval_scale, hmEv]
  change 0 ≤ offInt + w * M - 4 * (j : Int) at hr0
  change offInt + w * M - 4 * (j : Int) < M at hr1
  unfold checkNoHitsW at hcheck
  dsimp only at hcheck
  split at hcheck
  · exfalso
    rename_i hb
    rcases Bool.or_eq_true_iff.mp hb with hgt | hlt
    · have := alwaysGt0_sound hdom hgt
      rw [Aff2.eval_sub, Aff2.eval_scale, haEv] at this; omega
    · have := alwaysLt0_sound hdom hlt
      rw [Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_addC, Aff2.eval_sub, haEv, hmEv] at this; omega
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩
  have hdm := stepPos12_divmod (k := k) (Q := Q) (off := offInt) (j := j) (w := w) hr0 hr1
  let q : Int := Q - w - (j : Int)
  apply occ4Cf_eq_false_of_ne hdm.1 hdm.2
  · -- S1 impossible
    intro hrzero
    have ha4 : aVal.eval (m : Int) t = 4 * (j : Int) := by rw [haEv]; dsimp only [M] at hrzero ⊢; omega
    split at hok1
    · rename_i j1 hd4
      have hj1eq : j1.eval (m : Int) t = (j : Int) := by
        have := exactDivConst_always_sound hdom hd4
        rw [ha4] at this; omega
      rcases Bool.or_eq_true_iff.mp hok1 with hlt | hgt
      · have := alwaysLt0_sound hdom hlt; rw [Aff2.eval_sub, hj1eq] at this; omega
      · have := alwaysGt0_sound hdom hgt; rw [Aff2.eval_sub, hj1eq] at this; omega
    · rename_i hd4; exact exactDivConst_never_sound hdom hd4 (j : Int) ha4
    · cases hok1
  · -- S2 impossible
    intro hr2
    apply branchDivMod_sound hdom (by rw [hmEv]; omega) hok2
    intro du _ uAff hdu _ huAff hc2
    rw [hmEv] at huAff
    have hQwMod : (Q - w) % M = uAff.eval (m : Int) t := by
      have hqm := Q_emod_m k t rGrp (-w)
      have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-w) = Q - w := by dsimp only [Q, D1]; omega
      have hrhs : -3 * t - rGrp * (3 * (k : Int) + 1) + (-w) =
          (((Aff2.tVar.scale (-3)).sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).addC (-w)).eval (m : Int) t := by
        rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_tVar, Aff2.eval_scale, hd1Ev]
      rw [← hlhs, hqm, hrhs, huAff]
    have hwrap : ∃ wrap : Int, wrap ∈ ([0, 1] : List Int) ∧
        q % M = uAff.eval (m : Int) t + wrap * M - (j : Int) := by
      rcases sub_emod_cases (x := Q - w) (M := M) (j := j) (by omega) (by omega) with h0 | h1
      · exact ⟨0, by simp, by rw [← hQwMod]; dsimp only [q]; rw [h0.2.1]; omega⟩
      · exact ⟨1, by simp, by rw [← hQwMod]; dsimp only [q]; rw [h1.2.1]; omega⟩
    rcases hwrap with ⟨wrap, hwm, hqM⟩
    simp only [List.all_eq_true] at hc2
    have hcw := hc2 wrap hwm
    let num2 := ((aVal.sub uAff).sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 12).addC 1).scale wrap)).addC (-1)
    have hnum2 : num2.eval (m : Int) t = 3 * (j : Int) := by
      dsimp only [num2]; rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, haEv, hmEv]
      dsimp only [q, M] at hqM hr2 ⊢; omega
    have hqM0 : 0 ≤ q % M := Int.emod_nonneg q (by omega)
    apply branchAddGe0_sound hdu (by rw [Aff2.eval_sub, Aff2.eval_scale, hnum2]; omega) hcw
    intro d1 hd1 hc2_1
    apply branchAddGe0_sound hd1 (by rw [Aff2.eval_sub, Aff2.eval_scale, hnum2]; omega) hc2_1
    intro d2 hd2 hc2_2
    apply branchAddGe0_sound hd2 (by rw [Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, haEv, hnum2]; omega) hc2_2
    intro d3 hd3 hc2_3
    apply branchAddGe0_sound hd3 (by rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, Aff2.eval_scale, hmEv, haEv, hnum2]; omega) hc2_3
    intro d4 hd4 hc2_4
    have h3w : 3 * wrap * M = 3 * (wrap * M) := by rw [Int.mul_assoc]
    apply branchAddGe0_sound hd4 (by rw [Aff2.eval_sub, Aff2.eval_add, Aff2.eval_scale, Aff2.eval_scale, hmEv, hnum2, h3w]; omega) hc2_4
    intro d5 hd5 hc2_5
    have hqMlt : q % M ≤ M - 2 := by dsimp only [q, M] at hr1 hr2 ⊢; omega
    apply branchAddGe0_sound hd5 (by rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_add, Aff2.eval_scale, Aff2.eval_scale, hmEv, hnum2, h3w]; omega) hc2_5
    intro _ _ hnev
    exact exactDivConst_never_sound hdu (beq_iff_eq.mp hnev) (j : Int) hnum2
  · -- S3 impossible
    intro ⟨hi3lt, hr3⟩
    apply branchDivMod_sound hdom (by rw [hh1Ev]; omega) hok3
    intro dx qhShift xAff hdx hqh hxAff hc3a
    rw [hh1Ev] at hqh hxAff
    have hqhPair := Q_ediv_emod_h1 k t rGrp (-w)
    have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-w) = Q - w := by dsimp only [Q, D1]; omega
    have hrhs : -2 * t - rGrp * (3 * (k : Int) + 1) + (-w) =
        (((Aff2.tVar.scale (-2)).sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).addC (-w)).eval (m : Int) t := by
      rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_tVar, Aff2.eval_scale, hd1Ev]
    rw [hlhs, hrhs] at hqhPair
    have hQwModH : (Q - w) % H1 = xAff.eval (m : Int) t := by rw [hqhPair.1, hxAff]
    have hQwDivH : (Q - w) / H1 = -2 * t + qhShift := by rw [hqhPair.2, hqh]
    apply branchDivMod_sound hdx (by rw [hmEv]; omega) hc3a
    intro dxb _ bOrig hdxb _ hbOrig hc3b
    rw [hmEv] at hbOrig
    have hbOrigEq : ((Q - w) / H1) % M = bOrig.eval (m : Int) t := by
      have hev : ((Aff2.tVar.scale (-2)).addC qhShift).eval (m : Int) t = (Q - w) / H1 := by
        rw [Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_tVar, hQwDivH]
      rw [← hev, hbOrig]
    have hwrap : ∃ wrap : Int, wrap ∈ ([0, 1] : List Int) ∧
        q % H1 = xAff.eval (m : Int) t + wrap * H1 - (j : Int) ∧
        q / H1 = (Q - w) / H1 - wrap := by
      rcases sub_emod_cases (x := Q - w) (M := H1) (j := j) (by omega) (by omega) with h0 | h1
      · exact ⟨0, by simp, by rw [← hQwModH]; dsimp only [q]; rw [h0.2.1]; omega, by dsimp only [q]; rw [h0.2.2]; omega⟩
      · exact ⟨1, by simp, by rw [← hQwModH]; dsimp only [q]; rw [h1.2.1]; omega, by dsimp only [q]; exact h1.2.2⟩
    rcases hwrap with ⟨wrap, hwm, hqHmod, hqHdiv⟩
    simp only [List.all_eq_true] at hc3b
    have hcw := hc3b wrap hwm
    apply branchDivMod_sound hdxb (by rw [hmEv]; omega) hcw
    intro dxb2 _ bq hdxb2 _ hbq hc3c
    rw [hmEv] at hbq
    have hbqEq : (q / H1) % M = bq.eval (m : Int) t := by
      rw [hqHdiv, int_emod_sub_eq, hbOrigEq]
      have hev : (bOrig.addC (-wrap)).eval (m : Int) t = bOrig.eval (m : Int) t - wrap := by
        rw [Aff2.eval_addC]; omega
      rw [← hev, hbq]
    let delta : Int := if ((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1) then 1 else 0
    have hdm : delta ∈ ([0, 1] : List Int) := by dsimp only [delta]; split <;> simp
    simp only [List.all_eq_true] at hc3c
    have hcd := hc3c delta hdm
    let xw := xAff.add ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 6).addC 1).scale wrap)
    let num3 := (aVal.sub (xw.scale 2)).addC (-1 - delta)
    have hxwEv : xw.eval (m : Int) t = xAff.eval (m : Int) t + wrap * H1 := by
      dsimp only [xw]; rw [Aff2.eval_add, Aff2.eval_scale, hh1Ev]
    have hnum3 : num3.eval (m : Int) t = 2 * (j : Int) := by
      dsimp only [num3]; rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, haEv, hxwEv]
      dsimp only [q, M, H1, delta] at hqHmod hr3 ⊢; omega
    have hi30 : 0 ≤ q % H1 := Int.emod_nonneg q (by omega)
    apply branchAddGe0_sound hdxb2 (by rw [Aff2.eval_sub, Aff2.eval_scale, hnum3]; omega) hcd
    intro d1 hd1 hc3_1
    apply branchAddGe0_sound hd1 (by rw [Aff2.eval_sub, Aff2.eval_scale, hnum3]; omega) hc3_1
    intro d2 hd2 hc3_2
    apply branchAddGe0_sound hd2 (by rw [Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, haEv, hnum3]; omega) hc3_2
    intro d3 hd3 hc3_3
    apply branchAddGe0_sound hd3 (by rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, Aff2.eval_scale, Aff2.eval_scale, hmEv, haEv, hnum3]; omega) hc3_3
    intro d4 hd4 hc3_4
    have h2i3 : ((xw.scale 2).sub num3).eval (m : Int) t = 2 * (q % H1) := by
      rw [Aff2.eval_sub, Aff2.eval_scale, hxwEv, hnum3]; omega
    apply branchAddGe0_sound hd4 (by rw [h2i3]; omega) hc3_4
    intro d5 hd5 hc3_5
    apply branchAddGe0_sound hd5 (by rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, hhEv, h2i3]; dsimp only [q, H1, H] at hi3lt ⊢; omega) hc3_5
    intro d6 hd6 hfin
    have hfinish : (match exactDivConst st bq 2 with
        | .never => delta == 1
        | .always _ =>
          if delta == 1 then isUnsat ((((xw.scale 2).sub num3).sub bq) :: d6) st
          else isUnsat (((bq.sub ((xw.scale 2).sub num3)).addC (-1)) :: d6) st
        | .maybe => false) = true → False := by
      intro hfb
      cases hdb : exactDivConst st bq 2 with
      | maybe => simp only [hdb] at hfb; cases hfb
      | never =>
        simp only [hdb, beq_iff_eq] at hfb
        have hbodd : ((q / H1) % M) % 2 ≠ 0 := by
          rw [hbqEq]; exact int_mod_two_ne_zero_of_forall (exactDivConst_never_sound hd6 hdb)
        dsimp only [delta] at hfb
        have hnot : ¬ (((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1)) := fun h => hbodd h.1
        simp only [hnot, ↓reduceIte] at hfb; omega
      | always _ =>
        simp only [hdb] at hfb
        have hbeven : ((q / H1) % M) % 2 = 0 := by
          rw [hbqEq]; exact int_mod_two_eq_zero_of_mul (exactDivConst_always_sound hd6 hdb)
        by_cases hcond : ((q / H1) % M) % 2 = 0 ∧ (q / H1) % M ≤ 2 * (q % H1)
        · have hd1eq : delta = 1 := by dsimp only [delta]; split <;> first | rfl | contradiction
          simp only [hd1eq, beq_self_eq_true, ↓reduceIte] at hfb
          apply isUnsat_sound (dom := ((xw.scale 2).sub num3).sub bq :: d6) (st := st) (m := (m : Int)) (t := t) _ hfb
          refine ⟨fun L hL => ?_, hd6.2⟩
          rcases List.mem_cons.mp hL with rfl | hmem
          · rw [Aff2.eval_sub, h2i3, ← hbqEq]; omega
          · exact hd6.1 L hmem
        · have hd0eq : delta = 0 := by dsimp only [delta]; split <;> first | rfl | contradiction
          simp only [hd0eq, show ((0 : Int) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hfb
          apply isUnsat_sound (dom := (bq.sub ((xw.scale 2).sub num3)).addC (-1) :: d6) (st := st) (m := (m : Int)) (t := t) _ hfb
          refine ⟨fun L hL => ?_, hd6.2⟩
          rcases List.mem_cons.mp hL with rfl | hmem
          · rw [Aff2.eval_addC, Aff2.eval_sub, h2i3, ← hbqEq]
            have : ¬ ((q / H1) % M ≤ 2 * (q % H1)) := fun hle => hcond ⟨hbeven, hle⟩
            omega
          · exact hd6.1 L hmem
    split at hfin
    · rename_i hnev2; exact exactDivConst_never_sound hd6 hnev2 (j : Int) hnum3
    · exact hfinish hfin
  · -- S4 impossible
    intro ⟨hi4lt, hr4⟩
    apply branchDivMod_sound hdom (by rw [hc1Ev]; omega) hok4
    intro dy qcShift yAff hdy hqc hyAff hc4a
    rw [hc1Ev] at hqc hyAff
    have hqcPair := Q_ediv_emod_c1 k t rGrp (-w)
    have hlhs : -(4 * t + rGrp) * (3 * (k : Int) + 1) + (-w) = Q - w := by dsimp only [Q, D1]; omega
    have hrhs : -t - rGrp * (3 * (k : Int) + 1) + (-w) =
        ((Aff2.tVar.neg.sub ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 3).addC 1).scale rGrp)).addC (-w)).eval (m : Int) t := by
      rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_neg, Aff2.eval_tVar, Aff2.eval_scale, hd1Ev]
    rw [hlhs, hrhs] at hqcPair
    have hQwModC : (Q - w) % C1 = yAff.eval (m : Int) t := by rw [hqcPair.1, hyAff]
    have hQwDivC : -((Q - w) / C1) = 3 * t - qcShift := by rw [hqcPair.2, hqc]
    have hwrap : ∃ wrap : Int, wrap ∈ ([0, 1] : List Int) ∧
        q % C1 = yAff.eval (m : Int) t + wrap * C1 - (j : Int) ∧
        -(q / C1) = 3 * t - qcShift + wrap := by
      rcases sub_emod_cases (x := Q - w) (M := C1) (j := j) (by omega) (by omega) with h0 | h1
      · exact ⟨0, by simp, by rw [← hQwModC]; dsimp only [q]; rw [h0.2.1]; omega, by dsimp only [q]; rw [h0.2.2]; omega⟩
      · exact ⟨1, by simp, by rw [← hQwModC]; dsimp only [q]; rw [h1.2.1]; omega, by dsimp only [q]; rw [h1.2.2]; omega⟩
    rcases hwrap with ⟨wrap, hwm, hqCmod, hqCdiv⟩
    simp only [List.all_eq_true] at hc4a
    have hcw := hc4a wrap hwm
    let v : Int := fourthCorridorVInt k (-(q / C1)) (q % C1)
    have hvb := fourthCorridorVInt_bounds k (-(q / C1)) (q % C1)
    have hvm : v ∈ ([1, 2, 3] : List Int) := by
      have : v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with h | h | h <;> simp [h]
    have hcv := hcw v hvm
    let yw := yAff.add ((((⟨2, 0, (parity : Int)⟩ : Aff2).scale 4).addC 1).scale wrap)
    let j4 := (aVal.sub (yw.scale 3)).addC (-v)
    have hywEv : yw.eval (m : Int) t = yAff.eval (m : Int) t + wrap * C1 := by
      dsimp only [yw]; rw [Aff2.eval_add, Aff2.eval_scale, hc1Ev]
    have hj4Ev : j4.eval (m : Int) t = (j : Int) := by
      dsimp only [j4]; rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_scale, haEv, hywEv]
      dsimp only [q, M, C1, v] at hqCmod hr4 ⊢; omega
    have hi40 : 0 ≤ q % C1 := Int.emod_nonneg q (by omega)
    apply branchAddGe0_sound hdy (by rw [Aff2.eval_sub, hj4Ev]; omega) hcv
    intro d1 hd1 hc4_1
    apply branchAddGe0_sound hd1 (by rw [Aff2.eval_sub, hj4Ev]; omega) hc4_1
    intro d2 hd2 hc4_2
    apply branchAddGe0_sound hd2 (by rw [Aff2.eval_sub, Aff2.eval_scale, haEv, hj4Ev]; omega) hc4_2
    intro d3 hd3 hc4_3
    apply branchAddGe0_sound hd3 (by rw [Aff2.eval_addC, Aff2.eval_sub, Aff2.eval_sub, Aff2.eval_scale, hmEv, haEv, hj4Ev]; omega) hc4_3
    intro d4 hd4 hc4_4
    have hi4Ev : (yw.sub j4).eval (m : Int) t = q % C1 := by
      rw [Aff2.eval_sub, hywEv, hj4Ev]; omega
    apply branchAddGe0_sound hd4 (by rw [hi4Ev]; omega) hc4_4
    intro d5 hd5 hc4_5
    apply branchAddGe0_sound hd5 (by rw [Aff2.eval_addC, Aff2.eval_sub, hcEv, hi4Ev]; dsimp only [q, C1, C] at hi4lt ⊢; omega) hc4_5
    intro d6 hd6 hc4_6
    apply branchCorridorV_sound hd6 hkEv hc4_6
    intro _ vAct _ hvAct hne
    have hsqEv : (((Aff2.tVar.scale 3).addC (-qcShift)).addC wrap).eval (m : Int) t = -(q / C1) := by
      rw [Aff2.eval_addC, Aff2.eval_addC, Aff2.eval_scale, Aff2.eval_tVar, hqCdiv]; omega
    rw [hsqEv, hi4Ev] at hvAct
    have hne' : vAct ≠ v := bne_iff_ne.mp hne
    exact hne' hvAct.symm

theorem checkNoHits_sound {dom st parity rGrp offInt loAff hiAff} {m : Nat} {t : Int}
    (hdom : DomHolds dom st (m : Int) t)
    (hoff1 : -5 ≤ offInt) (hoff2 : offInt ≤ 4)
    (hcheck : checkNoHits dom st parity rGrp offInt loAff hiAff = true) :
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    ∀ j : Nat, 1 ≤ j → j ≤ 3 * k →
      loAff.eval (m : Int) t ≤ (j : Int) → (j : Int) ≤ hiAff.eval (m : Int) t →
      occ4Cf k (stepPos12 k Q j offInt) = false := by
  dsimp only
  intro j hj1 hj3k hlo hhi
  unfold checkNoHits at hcheck
  apply branchAddGe0_sound hdom (by rw [Aff2.eval_sub]; omega) hcheck
  intro d hd hall
  simp only [List.all_eq_true] at hall
  rcases wrap_cases_12 hoff1 hoff2 hj1 hj3k with h0 | h1 | h2
  · exact checkNoHitsW_sound hd hlo hhi hj3k (by simpa using h0.1) (by simpa using h0.2) (hall 0 (by simp))
  · exact checkNoHitsW_sound hd hlo hhi hj3k (by simpa using h1.1) (by simpa using h1.2) (hall 1 (by simp))
  · exact checkNoHitsW_sound hd hlo hhi hj3k (by simpa using h2.1) (by simpa using h2.2) (hall 2 (by simp))

/-! ### 4. Group, Regime & Chain specifications + soundness -/

structure HitSpec where
  jAff : Aff2
  lbls : List Nat
  deriving Repr, DecidableEq

structure GroupSpec where
  offIn : Int
  offOut : Int
  hits : List HitSpec
  deriving Repr, DecidableEq

structure RegimeSpec where
  ca : Int
  da : Int
  cb : Int
  db : Int
  groups : List GroupSpec
  deriving Repr, DecidableEq

theorem hit_step_any (k : Nat) (Q off : Int) (j : Nat) (lbls : List Nat)
    (hocc : ∀ i : Nat, i < lbls.length → occ4Cf k (stepPos12 k Q (j + 1) (off - (i : Int))) = true)
    (hopen : occ4Cf k (stepPos12 k Q (j + 1) (off - (lbls.length : Int))) = false) :
    IsBStep12 (occ4Cf k) (12 * (k : Int) + 5) (stepPos12 k Q j off)
      (stepPos12 k Q (j + 1) (off - (lbls.length : Int))) := by
  unfold IsBStep12
  rw [stepPos12_sub_E]
  have hdiff : stepPos12 k Q (j + 1) (off - (lbls.length : Int)) =
      stepPos12 k Q (j + 1) off - (lbls.length : Int) := by unfold stepPos12; omega
  refine ⟨hopen, by omega, ?_⟩
  intro x hx1 hx2
  let idx : Nat := (stepPos12 k Q (j + 1) off - x).toNat
  have hidx : idx < lbls.length := by dsimp only [idx]; omega
  have hxeq : x = stepPos12 k Q (j + 1) (off - (idx : Int)) := by
    have hidxI : (idx : Int) = stepPos12 k Q (j + 1) off - x := by dsimp only [idx]; omega
    unfold stepPos12 at hidxI ⊢; omega
  rw [hxeq]
  exact hocc idx hidx

def checkHitLbls (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp : Int) (jAff : Aff2) (curOff : Int) : List Nat → Bool
  | [] => checkLowerSym dom st parity rGrp jAff ((jAff.scale (-4)).addC curOff) 0
  | lbl :: rest =>
    (1 ≤ lbl && lbl ≤ 4) &&
    checkLowerSym dom st parity rGrp jAff ((jAff.scale (-4)).addC curOff) lbl &&
    checkHitLbls dom st parity rGrp jAff (curOff - 1) rest

theorem checkHitLbls_sound {dom st parity rGrp jAff} {m : Nat} {t : Int}
    (hdom : DomHolds dom st (m : Int) t)
    (hj0 : 1 ≤ jAff.eval (m : Int) t) :
    ∀ (lbls : List Nat) (curOff : Int),
      checkHitLbls dom st parity rGrp jAff curOff lbls = true →
      let k := 2 * m + parity
      let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
      let jN := jAff.eval (m : Int) t |>.toNat
      IsBStep12 (occ4Cf k) (12 * (k : Int) + 5)
        (stepPos12 k Q (jN - 1) curOff)
        (stepPos12 k Q jN (curOff - (lbls.length : Int))) := by
  intro lbls
  have haux : ∀ (ls : List Nat) (off : Int),
      checkHitLbls dom st parity rGrp jAff off ls = true →
      (∀ i : Nat, i < ls.length →
        occ4Cf (2 * m + parity)
          (stepPos12 (2 * m + parity) (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1))
            (jAff.eval (m : Int) t).toNat (off - (i : Int))) = true) ∧
      occ4Cf (2 * m + parity)
        (stepPos12 (2 * m + parity) (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1))
          (jAff.eval (m : Int) t).toNat (off - (ls.length : Int))) = false := by
    intro ls
    induction ls with
    | nil =>
      intro off hc
      simp only [checkHitLbls, List.length_nil] at hc ⊢
      refine ⟨fun i hi => by omega, ?_⟩
      have hs := checkLowerSym_sound hdom hc
      have hpos : stepPos12 (2 * m + parity) (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1))
          (jAff.eval (m : Int) t).toNat (off - ((0 : Nat) : Int)) =
          ((-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1)) - jAff.eval (m : Int) t) *
            (12 * ((2 * m + parity : Nat) : Int) + 1) +
            ((jAff.scale (-4)).addC off).eval (m : Int) t := by
        unfold stepPos12
        rw [Aff2.eval_addC, Aff2.eval_scale]
        have hnat : ((jAff.eval (m : Int) t).toNat : Int) = jAff.eval (m : Int) t := by omega
        rw [hnat]; omega
      rw [hpos]; exact hs
    | cons lbl rest ih =>
      intro off hc
      simp only [checkHitLbls, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hl1, _⟩, hsym⟩, hrest⟩
      have h1 := checkLowerSym_sound hdom hsym
      have hlblne : (lbl != 0) = true := by
        have : lbl ≠ 0 := by omega
        exact bne_iff_ne.mpr this
      rw [hlblne] at h1
      have h2 := ih (off - 1) hrest
      have hpos : stepPos12 (2 * m + parity) (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1))
          (jAff.eval (m : Int) t).toNat off =
          ((-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1)) - jAff.eval (m : Int) t) *
            (12 * ((2 * m + parity : Nat) : Int) + 1) +
            ((jAff.scale (-4)).addC off).eval (m : Int) t := by
        unfold stepPos12
        rw [Aff2.eval_addC, Aff2.eval_scale]
        have hnat : ((jAff.eval (m : Int) t).toNat : Int) = jAff.eval (m : Int) t := by omega
        rw [hnat]; omega
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero =>
          have h0 : off - ((0 : Nat) : Int) = off := by omega
          rw [h0, hpos]; exact h1
        | succ i' =>
          have hsub : off - ((i' + 1 : Nat) : Int) = (off - 1) - (i' : Int) := by omega
          rw [hsub]
          exact h2.1 i' (by simp at hi; omega)
      · have hsub : off - (((lbl :: rest).length : Nat) : Int) = (off - 1) - (rest.length : Int) := by
          simp only [List.length_cons]; omega
        rw [hsub]; exact h2.2
  intro curOff hc
  dsimp only
  have hres := haux lbls curOff hc
  have hjN : ((jAff.eval (m : Int) t).toNat - 1) + 1 = (jAff.eval (m : Int) t).toNat := by omega
  have hstep := hit_step_any (2 * m + parity)
    (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1))
    curOff ((jAff.eval (m : Int) t).toNat - 1) lbls
    (by simpa [hjN] using hres.1) (by simpa [hjN] using hres.2)
  simpa [hjN] using hstep

def checkHitsAux (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp : Int) (curOff : Int) (curLo : Aff2) (offOut : Int) :
    List HitSpec → Bool
  | [] =>
    let dAff : Aff2 := ⟨6, 0, 3 * (parity : Int)⟩
    decide (-5 ≤ curOff ∧ curOff ≤ 4) &&
    checkNoHits dom st parity rGrp curOff curLo dAff &&
    (curOff + 1 == offOut)
  | h :: rest =>
    let dAff : Aff2 := ⟨6, 0, 3 * (parity : Int)⟩
    decide (-5 ≤ curOff ∧ curOff ≤ 4) &&
    alwaysGe0 dom st (h.jAff.sub curLo) &&
    alwaysGe0 dom st (dAff.sub h.jAff) &&
    checkNoHits dom st parity rGrp curOff curLo (h.jAff.addC (-1)) &&
    checkHitLbls dom st parity rGrp h.jAff curOff h.lbls &&
    checkHitsAux dom st parity rGrp (curOff - (h.lbls.length : Int)) (h.jAff.addC 1) offOut rest

def checkGroupFamily (dom : List Aff2) (st : Option (Int × Int))
    (parity : Nat) (rGrp : Int) (grp : GroupSpec) : Bool :=
  checkHitsAux dom st parity rGrp grp.offIn (Aff2.const 1) grp.offOut grp.hits

theorem checkHitsAux_sound {dom st parity rGrp offOut} {m : Nat} {t : Int}
    (hdom : DomHolds dom st (m : Int) t) :
    ∀ (hits : List HitSpec) (curOff : Int) (curLo : Aff2),
      1 ≤ curLo.eval (m : Int) t →
      curLo.eval (m : Int) t ≤ 3 * ((2 * m + parity : Nat) : Int) + 1 →
      checkHitsAux dom st parity rGrp curOff curLo offOut hits = true →
      let k := 2 * m + parity
      let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
      let prevN := (curLo.eval (m : Int) t - 1).toNat
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k - prevN)
        (stepPos12 k Q prevN curOff)
        ((Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + offOut) := by
  intro hits
  induction hits with
  | nil =>
    intro curOff curLo hlo1 hlo2 hc
    dsimp only
    simp only [checkHitsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨ho1, ho2⟩, hno⟩, hout⟩
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    let prevN := (curLo.eval (m : Int) t - 1).toNat
    have hdEv : (⟨6, 0, 3 * (parity : Int)⟩ : Aff2).eval (m : Int) t = 3 * (k : Int) := by
      simp only [Aff2.eval, k]; omega
    have hfree := free_run_bIter k Q curOff prevN (3 * k) (by dsimp only [prevN]; omega)
      (fun j hj1 hj2 => checkNoHits_sound hdom ho1 ho2 hno j (by omega) hj2
        (by dsimp only [prevN] at hj1; omega) (by rw [hdEv]; omega))
    rw [stepPos12_end, hout] at hfree
    exact hfree
  | cons h rest ih =>
    intro curOff curLo hlo1 hlo2 hc
    dsimp only
    simp only [checkHitsAux, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨ho1, ho2⟩, hgeLo⟩, hleD⟩, hno⟩, hlbl⟩, hrest⟩
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    let prevN := (curLo.eval (m : Int) t - 1).toNat
    let jN := (h.jAff.eval (m : Int) t).toNat
    have hdEv : (⟨6, 0, 3 * (parity : Int)⟩ : Aff2).eval (m : Int) t = 3 * (k : Int) := by
      simp only [Aff2.eval, k]; omega
    have hjLo : curLo.eval (m : Int) t ≤ h.jAff.eval (m : Int) t := by
      have := alwaysGe0_sound hdom hgeLo; rw [Aff2.eval_sub] at this; omega
    have hjHi : h.jAff.eval (m : Int) t ≤ 3 * (k : Int) := by
      have := alwaysGe0_sound hdom hleD; rw [Aff2.eval_sub, hdEv] at this; omega
    have hfree := free_run_bIter k Q curOff prevN (jN - 1) (by dsimp only [prevN, jN]; omega)
      (fun j hj1 hj2 => checkNoHits_sound hdom ho1 ho2 hno j (by omega) (by dsimp only [jN] at hj2; omega)
        (by dsimp only [prevN] at hj1; omega) (by rw [Aff2.eval_addC]; dsimp only [jN] at hj2; omega))
    have hstep := checkHitLbls_sound hdom (by omega) h.lbls curOff hlbl
    have hpre : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (jN - prevN)
        (stepPos12 k Q prevN curOff)
        (stepPos12 k Q jN (curOff - (h.lbls.length : Int))) := by
      have hlen : (jN - 1 - prevN) + 1 = jN - prevN := by dsimp only [prevN, jN]; omega
      rw [← hlen]
      exact ⟨stepPos12 k Q (jN - 1) curOff, hfree, hstep⟩
    have hnext := ih (curOff - (h.lbls.length : Int)) (h.jAff.addC 1)
      (by rw [Aff2.eval_addC]; omega) (by rw [Aff2.eval_addC]; omega) hrest
    have hjEq : ((h.jAff.addC 1).eval (m : Int) t - 1).toNat = jN := by
      rw [Aff2.eval_addC]; dsimp only [jN]; omega
    rw [hjEq] at hnext
    have hall := bIter12_add hpre hnext
    have hlenAll : (jN - prevN) + (3 * k - jN) = 3 * k - prevN := by dsimp only [prevN, jN]; omega
    rw [hlenAll] at hall
    exact hall

theorem checkGroupFamily_sound {dom st parity rGrp grp} {m : Nat} {t : Int}
    (hdom : DomHolds dom st (m : Int) t)
    (hcheck : checkGroupFamily dom st parity rGrp grp = true) :
    let k := 2 * m + parity
    let Q := -(4 * t + rGrp) * (3 * (k : Int) + 1)
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      (Q * (12 * (k : Int) + 1) + grp.offIn)
      ((Q - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + grp.offOut) := by
  have h := checkHitsAux_sound hdom grp.hits grp.offIn (Aff2.const 1)
    (by rw [Aff2.eval_const]; omega) (by rw [Aff2.eval_const]; omega) hcheck
  dsimp only at h
  have h0 : ((Aff2.const 1).eval (m : Int) t - 1).toNat = 0 := by rw [Aff2.eval_const]; rfl
  rw [h0, Nat.sub_zero] at h
  have hs0 : stepPos12 (2 * m + parity) (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1)) 0 grp.offIn =
      (-(4 * t + rGrp) * (3 * ((2 * m + parity : Nat) : Int) + 1)) * (12 * ((2 * m + parity : Nat) : Int) + 1) + grp.offIn := by
    unfold stepPos12; simp
  rw [hs0] at h
  exact h

/-! ### 5. Regime, Chain, Terminal `R` & Master Merger Theorem -/

def checkGroupsSeq (dom : List Aff2) (st : Option (Int × Int)) (parity : Nat) :
    Int → List GroupSpec → Bool
  | _, [] => true
  | r, [g] => checkGroupFamily dom st parity r g
  | r, g1 :: g2 :: rest =>
    (g1.offOut == g2.offIn) &&
    checkGroupFamily dom st parity r g1 &&
    checkGroupsSeq dom st parity (r + 1) (g2 :: rest)

def checkRegime (parity : Nat) (m0 : Int) (reg : RegimeSpec) : Bool :=
  let dom : List Aff2 := [⟨1, 0, -m0⟩, ⟨-reg.ca, 1, -reg.da⟩, ⟨reg.cb, -1, reg.db⟩]
  let isSingle := reg.ca == reg.cb && reg.da == reg.db
  let st : Option (Int × Int) := if isSingle then some (reg.ca, reg.da) else none
  let nonEmpty := alwaysGe0 [⟨1, 0, -m0⟩] none ⟨reg.cb - reg.ca, 0, reg.db - reg.da⟩
  let loopOk := if isSingle then true else
    match reg.groups with
    | [g0, _, _, g3] => g3.offOut == g0.offIn
    | _ => false
  nonEmpty && loopOk && checkGroupsSeq dom st parity 0 reg.groups

def checkLinksAux (curCa curDa curOff : Int) (parity : Nat) : List RegimeSpec → Bool
  | [] => false
  | [last] =>
    last.ca == curCa && last.da == curDa &&
    last.cb == last.ca && last.db == last.da &&
    last.ca == 18 && last.da == 1 + 9 * (parity : Int) &&
    match last.groups with
    | [g0, _, g2] => g0.offIn == curOff && g2.offOut == -1
    | _ => false
  | reg :: rest =>
    reg.ca == curCa && reg.da == curDa &&
    match reg.groups with
    | [g0, _, _, g3] => g0.offIn == curOff && checkLinksAux reg.cb (reg.db + 1) g3.offOut parity rest
    | _ => false

def checkRegimeLinks (parity : Nat) (m0 : Int) (regs : List RegimeSpec) : Bool :=
  decide (3 ≤ m0) && checkLinksAux 0 0 (-1) parity regs

def checkRegimeChain (parity : Nat) (m0 : Int) (regs : List RegimeSpec) : Bool :=
  checkRegimeLinks parity m0 regs && regs.all (checkRegime parity m0)

def checkTerminalR (parity : Nat) (m0 : Int) (term : List (Int × Int × GroupSpec)) : Bool :=
  decide (3 ≤ m0) &&
  match term with
  | [(0, 3, g0), (1, 0, g1), (1, 1, g2), (1, 2, g3)] =>
    let mkDom (dt : Int) : List Aff2 :=
      let da := 9 * (parity : Int) + dt
      [⟨1, 0, -m0⟩, ⟨-18, 1, -da⟩, ⟨18, -1, da⟩]
    let mkSt (dt : Int) : Option (Int × Int) := some (18, 9 * (parity : Int) + dt)
    g0.offIn == 4 && g0.offOut == g1.offIn && g1.offOut == g2.offIn &&
    g2.offOut == g3.offIn && g3.offOut == -1 &&
    checkGroupFamily (mkDom 0) (mkSt 0) parity 3 g0 &&
    checkGroupFamily (mkDom 1) (mkSt 1) parity 0 g1 &&
    checkGroupFamily (mkDom 1) (mkSt 1) parity 1 g2 &&
    checkGroupFamily (mkDom 1) (mkSt 1) parity 2 g3
  | _ => false

private theorem q_step_eq (k : Nat) (g : Int) :
    -(g * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1) = -((g + 1) * (3 * (k : Int) + 1)) := by
  rw [Int.add_mul, Int.one_mul]; omega

private theorem chain_4groups {k : Nat} {t : Int} {g0 g1 g2 g3 : GroupSpec}
    (h01 : g0.offOut = g1.offIn) (h12 : g1.offOut = g2.offIn) (h23 : g2.offOut = g3.offIn)
    (h0 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 0) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
      (((-(4 * t + 0) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offOut))
    (h1 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 1) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g1.offIn)
      (((-(4 * t + 1) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g1.offOut))
    (h2 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 2) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g2.offIn)
      (((-(4 * t + 2) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g2.offOut))
    (h3 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 3) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g3.offIn)
      (((-(4 * t + 3) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g3.offOut)) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (4 * (3 * k))
      ((-(4 * t) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
      ((-(4 * (t + 1)) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g3.offOut) := by
  have q0 : -(4 * t + 0) * (3 * (k : Int) + 1) = -(4 * t) * (3 * (k : Int) + 1) := by simp
  have q1 : -(4 * t) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 1) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t); simp only [Int.neg_mul] at this ⊢; omega
  have q2 : -(4 * t + 1) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 2) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t + 1); simp only [Int.neg_mul] at this ⊢
    have h4 : (4 * t + 1) + 1 = 4 * t + 2 := by omega
    rw [h4] at this; omega
  have q3 : -(4 * t + 2) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 3) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t + 2); simp only [Int.neg_mul] at this ⊢
    have h4 : (4 * t + 2) + 1 = 4 * t + 3 := by omega
    rw [h4] at this; omega
  have q4 : -(4 * t + 3) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * (t + 1)) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t + 3); simp only [Int.neg_mul] at this ⊢
    have h4 : (4 * t + 3) + 1 = 4 * (t + 1) := by omega
    rw [h4] at this; omega
  rw [q0, q1, h01] at h0
  rw [q2, h12] at h1
  rw [q3, h23] at h2
  rw [q4] at h3
  have h01' := bIter12_add h0 h1
  have h02' := bIter12_add h01' h2
  have h03' := bIter12_add h02' h3
  have hlen : 3 * k + 3 * k + 3 * k + 3 * k = 4 * (3 * k) := by omega
  rw [hlen] at h03'
  exact h03'

private theorem chain_3groups {k : Nat} {t : Int} {g0 g1 g2 : GroupSpec}
    (h01 : g0.offOut = g1.offIn) (h12 : g1.offOut = g2.offIn)
    (h0 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 0) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
      (((-(4 * t + 0) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offOut))
    (h1 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 1) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g1.offIn)
      (((-(4 * t + 1) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g1.offOut))
    (h2 : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * k)
      ((-(4 * t + 2) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g2.offIn)
      (((-(4 * t + 2) * (3 * (k : Int) + 1)) - (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g2.offOut)) :
    IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (3 * (3 * k))
      ((-(4 * t) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
      ((-(4 * t + 3) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g2.offOut) := by
  have q0 : -(4 * t + 0) * (3 * (k : Int) + 1) = -(4 * t) * (3 * (k : Int) + 1) := by simp
  have q1 : -(4 * t) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 1) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t); simp only [Int.neg_mul] at this ⊢; omega
  have q2 : -(4 * t + 1) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 2) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t + 1); simp only [Int.neg_mul] at this ⊢
    have h4 : (4 * t + 1) + 1 = 4 * t + 2 := by omega
    rw [h4] at this; omega
  have q3 : -(4 * t + 2) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) = -(4 * t + 3) * (3 * (k : Int) + 1) := by
    have := q_step_eq k (4 * t + 2); simp only [Int.neg_mul] at this ⊢
    have h4 : (4 * t + 2) + 1 = 4 * t + 3 := by omega
    rw [h4] at this; omega
  rw [q0, q1, h01] at h0
  rw [q2, h12] at h1
  rw [q3] at h2
  have h01' := bIter12_add h0 h1
  have h02' := bIter12_add h01' h2
  have hlen : 3 * k + 3 * k + 3 * k = 3 * (3 * k) := by omega
  rw [hlen] at h02'
  exact h02'

private theorem checkLinksAux_sound (parity : Nat) (m0 : Int) (m : Nat) (hm : m0 ≤ (m : Int)) :
    ∀ (regs : List RegimeSpec) (curCa curDa curOff : Int),
      checkLinksAux curCa curDa curOff parity regs = true →
      regs.all (checkRegime parity m0) = true →
      0 ≤ curCa * (m : Int) + curDa →
      let k := 2 * m + parity
      let tStart := curCa * (m : Int) + curDa
      let gEnd : Int := 36 * (k : Int) + 7
      tStart * 4 ≤ gEnd ∧
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((gEnd - 4 * tStart).toNat * (3 * k))
        ((-(4 * tStart) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + curOff)
        ((-gEnd * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) - 1) := by
  intro regs
  induction regs with
  | nil => intro _ _ _ h; simp [checkLinksAux] at h
  | cons reg rest ih =>
    intro curCa curDa curOff hlinks hall ht0
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hreg, hrest⟩
    let k := 2 * m + parity
    cases rest with
    | nil =>
      simp only [checkLinksAux, Bool.and_eq_true, beq_iff_eq] at hlinks
      rcases hlinks with ⟨⟨⟨⟨⟨⟨hca, hda⟩, hcb⟩, hdb⟩, h18⟩, h9⟩, hgrps⟩
      cases hgs : reg.groups with
      | nil => rw [hgs] at hgrps; cases hgrps
      | cons g0 r1 =>
        cases r1 with
        | nil => rw [hgs] at hgrps; cases hgrps
        | cons g1 r2 =>
          cases r2 with
          | nil => rw [hgs] at hgrps; cases hgrps
          | cons g2 r3 =>
            cases r3 with
            | cons _ _ => rw [hgs] at hgrps; cases hgrps
            | nil =>
              rw [hgs] at hgrps
              simp only [Bool.and_eq_true, beq_iff_eq] at hgrps
              rcases hgrps with ⟨hgin, hgout⟩
              unfold checkRegime at hreg
              rw [hgs, hcb, hdb] at hreg
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
                checkGroupsSeq, beq_iff_eq] at hreg
              rcases hreg with ⟨_, ⟨⟨h01, hc0⟩, ⟨⟨h12, hc1⟩, hc2⟩⟩⟩
              let tStart : Int := curCa * (m : Int) + curDa
              have htEq : reg.ca * (m : Int) + reg.da = tStart := by rw [hca, hda]
              have hdom : DomHolds [⟨1, 0, -m0⟩, ⟨-reg.ca, 1, -reg.da⟩, ⟨reg.ca, -1, reg.da⟩]
                  (some (reg.ca, reg.da)) (m : Int) tStart := by
                refine ⟨fun L hL => ?_, fun p hp => ?_⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                  rcases hL with rfl | rfl | rfl <;> simp only [Aff2.eval]
                  · omega
                  · rw [Int.neg_mul]; omega
                  · omega
                · injection hp with hp'; subst hp'; exact htEq.symm
              have hw0 := checkGroupFamily_sound hdom hc0
              have hw1 := checkGroupFamily_sound hdom hc1
              have hw2 := checkGroupFamily_sound hdom hc2
              have h3 := chain_3groups h01 h12 hw0 hw1 hw2
              have hgEnd : 4 * tStart + 3 = 36 * (k : Int) + 7 := by
                dsimp only [tStart, k]; rw [← hca, ← hda, h18, h9]; omega
              have htoNat : (36 * (k : Int) + 7 - 4 * tStart).toNat = 3 := by omega
              refine ⟨by omega, ?_⟩
              rw [htoNat]
              rw [hgin, hgout, hgEnd] at h3
              dsimp only [tStart, k] at h3 ⊢
              simpa [Int.sub_eq_add_neg] using h3
    | cons reg2 rest2 =>
      simp only [checkLinksAux, Bool.and_eq_true, beq_iff_eq] at hlinks
      rcases hlinks with ⟨⟨hca, hda⟩, hgrps⟩
      cases hgs : reg.groups with
      | nil => rw [hgs] at hgrps; cases hgrps
      | cons g0 r1 =>
        cases r1 with
        | nil => rw [hgs] at hgrps; cases hgrps
        | cons g1 r2 =>
          cases r2 with
          | nil => rw [hgs] at hgrps; cases hgrps
          | cons g2 r3 =>
            cases r3 with
            | nil => rw [hgs] at hgrps; cases hgrps
            | cons g3 r4 =>
              cases r4 with
              | cons _ _ => rw [hgs] at hgrps; cases hgrps
              | nil =>
                rw [hgs] at hgrps
                simp only [Bool.and_eq_true, beq_iff_eq] at hgrps
                rcases hgrps with ⟨hgin, hnextLinks⟩
                unfold checkRegime at hreg
                rw [hgs] at hreg
                simp only [Bool.and_eq_true, checkGroupsSeq, beq_iff_eq] at hreg
                rcases hreg with ⟨⟨hnonEmpty, hloop⟩, ⟨⟨h01, hc0⟩, ⟨⟨h12, hc1⟩, ⟨⟨h23, hc2⟩, hc3⟩⟩⟩⟩
                have hdom0 : DomHolds [⟨1, 0, -m0⟩] none (m : Int) 0 := by
                  refine ⟨fun L hL => ?_, fun _ hp => by cases hp⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                  subst hL; simp only [Aff2.eval]; omega
                have hleAB : reg.ca * (m : Int) + reg.da ≤ reg.cb * (m : Int) + reg.db := by
                  have := alwaysGe0_sound hdom0 hnonEmpty
                  simp only [Aff2.eval, Int.zero_mul, Int.add_zero, Int.sub_mul] at this; omega
                let tA : Int := reg.ca * (m : Int) + reg.da
                let tB : Int := reg.cb * (m : Int) + reg.db
                have htaEq : curCa * (m : Int) + curDa = tA := by dsimp only [tA]; rw [hca, hda]
                have htbNext : reg.cb * (m : Int) + (reg.db + 1) = tB + 1 := by dsimp only [tB]; omega
                have hih := ih reg.cb (reg.db + 1) g3.offOut hnextLinks hrest (by omega)
                rw [htbNext] at hih
                -- Prove walk across t ∈ [tA, tB] (length (tB - tA + 1).toNat * 4 groups)
                have hregWalk : IsBIter12 (occ4Cf k) (12 * (k : Int) + 5)
                    ((tB - tA + 1).toNat * (4 * (3 * k)))
                    ((-(4 * tA) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + curOff)
                    ((-(4 * (tB + 1)) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g3.offOut) := by
                  have hstepAt : ∀ t : Int, tA ≤ t → t ≤ tB →
                      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (4 * (3 * k))
                        ((-(4 * t) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
                        ((-(4 * (t + 1)) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g3.offOut) := by
                    intro t ht1 ht2
                    have hdomT : DomHolds [⟨1, 0, -m0⟩, ⟨-reg.ca, 1, -reg.da⟩, ⟨reg.cb, -1, reg.db⟩]
                        (if reg.ca = reg.cb ∧ reg.da = reg.db then some (reg.ca, reg.da) else none) (m : Int) t := by
                      refine ⟨fun L hL => ?_, fun p hp => ?_⟩
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                        rcases hL with rfl | rfl | rfl <;> simp only [Aff2.eval]
                        · omega
                        · rw [Int.neg_mul]; dsimp only [tA] at ht1; omega
                        · dsimp only [tB] at ht2; omega
                      · split at hp
                        · rename_i hsing
                          injection hp with hp'
                          subst hp'
                          simp only [tA, tB, hsing.1, hsing.2] at ht1 ht2 ⊢; omega
                        · cases hp
                    exact chain_4groups h01 h12 h23
                      (checkGroupFamily_sound hdomT hc0) (checkGroupFamily_sound hdomT hc1)
                      (checkGroupFamily_sound hdomT hc2) (checkGroupFamily_sound hdomT hc3)
                  by_cases hsing : reg.ca = reg.cb ∧ reg.da = reg.db
                  · have heqAB : tB = tA := by dsimp only [tA, tB]; rw [hsing.1, hsing.2]
                    have hlen1 : (tB - tA + 1).toNat = 1 := by omega
                    rw [hlen1, Nat.one_mul, heqAB, ← hgin]
                    exact hstepAt tA (Int.le_refl _) (by omega)
                  · simp only [hsing, ↓reduceIte, beq_iff_eq] at hloop
                    have hloopIter : ∀ len : Nat, tA + (len : Int) ≤ tB + 1 →
                        IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) (len * (4 * (3 * k)))
                          ((-(4 * tA) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn)
                          ((-(4 * (tA + (len : Int))) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + g0.offIn) := by
                      intro len
                      induction len with
                      | zero => intro _; simp [IsBIter12]
                      | succ len ihL =>
                        intro hle
                        have hprev := ihL (by omega)
                        have hst := hstepAt (tA + (len : Int)) (by omega) (by omega)
                        rw [hloop] at hst
                        have hcomb := bIter12_add hprev hst
                        have hmul : len * (4 * (3 * k)) + 4 * (3 * k) = (len + 1) * (4 * (3 * k)) := by
                          rw [Nat.add_mul, Nat.one_mul]
                        have hadd : tA + ((len + 1 : Nat) : Int) = tA + (len : Int) + 1 := by omega
                        rw [hmul, ← hadd] at hcomb
                        exact hcomb
                    have hfin := hloopIter (tB - tA + 1).toNat (by omega)
                    have htEnd : tA + ((tB - tA + 1).toNat : Int) = tB + 1 := by omega
                    rw [htEnd] at hfin
                    rw [hloop, ← hgin]
                    exact hfin
                have hcomb := bIter12_add hregWalk hih.2
                have hlenTot : (tB - tA + 1).toNat * (4 * (3 * k)) +
                    (36 * (k : Int) + 7 - 4 * (tB + 1)).toNat * (3 * k) =
                    (36 * (k : Int) + 7 - 4 * tA).toNat * (3 * k) := by
                  have h1 : (tB - tA + 1).toNat * 4 + (36 * (k : Int) + 7 - 4 * (tB + 1)).toNat =
                      (36 * (k : Int) + 7 - 4 * tA).toNat := by omega
                  calc (tB - tA + 1).toNat * (4 * (3 * k)) +
                        (36 * (k : Int) + 7 - 4 * (tB + 1)).toNat * (3 * k)
                      = ((tB - tA + 1).toNat * 4 + (36 * (k : Int) + 7 - 4 * (tB + 1)).toNat) * (3 * k) := by
                        rw [Nat.add_mul, Nat.mul_assoc]
                    _ = (36 * (k : Int) + 7 - 4 * tA).toNat * (3 * k) := by rw [h1]
                refine ⟨by omega, ?_⟩
                rw [htaEq, ← hlenTot]
                exact hcomb

theorem merge_of_chain_and_terminal (parity : Nat) (m0 : Int)
    (regs : List RegimeSpec) (term : List (Int × Int × GroupSpec))
    (hL : checkRegimeChain parity m0 regs = true)
    (hR : checkTerminalR parity m0 term = true)
    (m : Nat) (hm : m0 ≤ (m : Int)) :
    let k := 2 * m + parity
    ∃ L_end R_end : Int,
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) (-1) L_end ∧
      IsBIter12 (occ4Cf k) (12 * (k : Int) + 5) ((36 * k + 7) * (3 * k)) 4 R_end ∧
      R_end ≤ L_end ∧
      -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤ L_end := by
  dsimp only
  let k := 2 * m + parity
  unfold checkRegimeChain checkRegimeLinks at hL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
  rcases hL with ⟨⟨hm03, hlinks⟩, hall⟩
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  -- 1. Left path L_{36k+7}
  have hLwalk := (checkLinksAux_sound parity m0 m hm regs 0 0 (-1) hlinks hall (by simp)).2
  have hLlen : (36 * (k : Int) + 7 - 4 * (0 * (m : Int) + 0)).toNat = 36 * k + 7 := by omega
  have hLstart : (-(4 * (0 * (m : Int) + 0)) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) + -1 = -1 := by simp
  rw [hLlen, hLstart] at hLwalk
  -- 2. Right path R_{36k+7} via upper_envelope_iter (36k+3) + 4 terminal groups
  unfold checkTerminalR at hR
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
  rcases hR with ⟨_, hRt⟩
  split at hRt
  · rename_i g0 g1 g2 g3
    simp only [Bool.and_eq_true, beq_iff_eq] at hRt
    rcases hRt with ⟨⟨⟨⟨⟨⟨⟨⟨hgin, h01⟩, h12⟩, h23⟩, hgout⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
    have mkDomHolds : ∀ dt : Int,
        DomHolds [⟨1, 0, -m0⟩, ⟨-18, 1, -(9 * (parity : Int) + dt)⟩, ⟨18, -1, 9 * (parity : Int) + dt⟩]
          (some (18, 9 * (parity : Int) + dt)) (m : Int) (18 * (m : Int) + (9 * (parity : Int) + dt)) := by
      intro dt
      refine ⟨fun L hL => ?_, fun p hp => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl <;> simp only [Aff2.eval] <;> omega
      · injection hp with hp'; subst hp'; rfl
    have hw0 := checkGroupFamily_sound (mkDomHolds 0) hc0
    have hw1 := checkGroupFamily_sound (mkDomHolds 1) hc1
    have hw2 := checkGroupFamily_sound (mkDomHolds 1) hc2
    have hw3 := checkGroupFamily_sound (mkDomHolds 1) hc3
    dsimp only at hw0 hw1 hw2 hw3
    have ht0 : 4 * (18 * (m : Int) + (9 * (parity : Int) + 0)) + 3 = 36 * (k : Int) + 3 := by
      dsimp only [k]; omega
    have ht1 : 4 * (18 * (m : Int) + (9 * (parity : Int) + 1)) + 0 = 36 * (k : Int) + 4 := by
      dsimp only [k]; omega
    have ht2 : 4 * (18 * (m : Int) + (9 * (parity : Int) + 1)) + 1 = 36 * (k : Int) + 5 := by
      dsimp only [k]; omega
    have ht3 : 4 * (18 * (m : Int) + (9 * (parity : Int) + 1)) + 2 = 36 * (k : Int) + 6 := by
      dsimp only [k]; omega
    have hkEq : 2 * m + parity = k := rfl
    rw [hkEq] at hw0 hw1 hw2 hw3
    rw [ht0, hgin] at hw0
    rw [ht1, ← h01] at hw1
    rw [ht2, ← h12] at hw2
    rw [ht3, ← h23, hgout] at hw3
    have hq34 : -(36 * (k : Int) + 3) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) =
        -(36 * (k : Int) + 4) * (3 * (k : Int) + 1) := by
      have := q_step_eq k (36 * (k : Int) + 3); simp only [Int.neg_mul] at this ⊢
      have h4 : (36 * (k : Int) + 3) + 1 = 36 * (k : Int) + 4 := by omega
      rw [h4] at this; omega
    have hq45 : -(36 * (k : Int) + 4) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) =
        -(36 * (k : Int) + 5) * (3 * (k : Int) + 1) := by
      have := q_step_eq k (36 * (k : Int) + 4); simp only [Int.neg_mul] at this ⊢
      have h4 : (36 * (k : Int) + 4) + 1 = 36 * (k : Int) + 5 := by omega
      rw [h4] at this; omega
    have hq56 : -(36 * (k : Int) + 5) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) =
        -(36 * (k : Int) + 6) * (3 * (k : Int) + 1) := by
      have := q_step_eq k (36 * (k : Int) + 5); simp only [Int.neg_mul] at this ⊢
      have h4 : (36 * (k : Int) + 5) + 1 = 36 * (k : Int) + 6 := by omega
      rw [h4] at this; omega
    have hq67 : -(36 * (k : Int) + 6) * (3 * (k : Int) + 1) - (3 * (k : Int) + 1) =
        -(36 * (k : Int) + 7) * (3 * (k : Int) + 1) := by
      have := q_step_eq k (36 * (k : Int) + 6); simp only [Int.neg_mul] at this ⊢
      have h4 : (36 * (k : Int) + 6) + 1 = 36 * (k : Int) + 7 := by omega
      rw [h4] at this; omega
    rw [hq34] at hw0; rw [hq45] at hw1; rw [hq56] at hw2; rw [hq67] at hw3
    have hterm4 := bIter12_add (bIter12_add (bIter12_add hw0 hw1) hw2) hw3
    have hlen4 : 3 * k + 3 * k + 3 * k + 3 * k = 4 * (3 * k) := by omega
    rw [hlen4] at hterm4
    rcases exists_bIter12_occ4Cf k (by omega) (12 * (k : Int) + 5) ((36 * k + 3) * (3 * k)) 4 with ⟨rMid, hrMid⟩
    rcases exists_bIter12_occ4Cf k (by omega) (12 * (k : Int) + 5) (4 * (3 * k)) rMid with ⟨rEnd, hrEnd⟩
    have hmidBound := upper_envelope_iter k hk3 (36 * k + 3) hrMid
    have hmidCast : -(((36 * k + 3 : Nat) : Int) * (3 * (k : Int) + 1)) =
        -(36 * (k : Int) + 3) * (3 * (k : Int) + 1) := by
      have : ((36 * k + 3 : Nat) : Int) = 36 * (k : Int) + 3 := by omega
      rw [this, Int.neg_mul]
    rw [hmidCast] at hmidBound
    have hrEndLe := bIter12_mono hmidBound hrEnd hterm4
    have hrFull := bIter12_add hrMid hrEnd
    have hlenFull : (36 * k + 3) * (3 * k) + 4 * (3 * k) = (36 * k + 7) * (3 * k) := by
      rw [← Nat.add_mul]
    rw [hlenFull] at hrFull
    have hcorLo : -(30 * (k : Int) - 1) * (4 * (k : Int) + 1) * (12 * (k : Int) + 1) ≤
        (-(36 * (k : Int) + 7) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) - 1 := by
      have hrows : (36 * (k : Int) + 7) * (3 * (k : Int) + 1) + 1 ≤
          (30 * (k : Int) - 1) * (4 * (k : Int) + 1) := by
        have hk2 : 3 * (k : Int) ≤ (k : Int) * (k : Int) := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (3 : Int) ≤ (k : Int)) (by omega : (0 : Int) ≤ (k : Int))
          exact this
        have hexp1 : (36 * (k : Int) + 7) * (3 * (k : Int) + 1) =
            108 * ((k : Int) * (k : Int)) + 57 * (k : Int) + 7 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one]
          have h1 : 36 * (k : Int) * (3 * (k : Int)) = 108 * ((k : Int) * (k : Int)) := by
            rw [Int.mul_assoc 36, Int.mul_comm (k : Int) (3 * (k : Int)), Int.mul_assoc 3,
              ← Int.mul_assoc 36 3]; rfl
          omega
        have hexp2 : (30 * (k : Int) - 1) * (4 * (k : Int) + 1) =
            120 * ((k : Int) * (k : Int)) + 26 * (k : Int) - 1 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
          have h1 : 30 * (k : Int) * (4 * (k : Int)) = 120 * ((k : Int) * (k : Int)) := by
            rw [Int.mul_assoc 30, Int.mul_comm (k : Int) (4 * (k : Int)), Int.mul_assoc 4,
              ← Int.mul_assoc 30 4]; rfl
          omega
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hrows (by omega : (0 : Int) ≤ 12 * (k : Int) + 1)
      rw [Int.add_mul, Int.one_mul] at hmul
      simp only [Int.neg_mul] at hmul ⊢
      omega
    refine ⟨(-(36 * (k : Int) + 7) * (3 * (k : Int) + 1)) * (12 * (k : Int) + 1) - 1, rEnd,
      ?_, hrFull, ?_, hcorLo⟩
    · dsimp only [k] at hLwalk ⊢; exact hLwalk
    · omega
  · cases hRt

end SelfBanningRowsOpeningRunDeparture
