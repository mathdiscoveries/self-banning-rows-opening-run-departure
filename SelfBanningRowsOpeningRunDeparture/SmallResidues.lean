/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs

/-!
# Clocks for Symbols 1–3 and Departure Exclusion Off the Multiples of Six (`SmallResidues`)

Self-contained pure-kernel proofs of Section 3 of the theoretical report:

1. **Second symbol clock (`isSecondPos`, `second_symbol_iff`, `rowProj_two_periodic`,
   `rowProj_two_least_period`)**: for every `n ≥ 1`, `a_n(t) = n + 1` iff `(t / m) % m < n` and
   `t % m = 1 + (t / m) % m` (where `m = n + 1`), giving pure periodicity of `rowProj n 2` with
   exact least eventual period `(n + 1) ^ 2`.
2. **Third symbol clock for even `n = 2 * h` (`isThirdPos`, `third_symbol_iff`,
   `rowProj_three_periodic`, `rowProj_three_least_period`)**: for every `h ≥ 1`, exact closed-form
   characterization of `a_{2h}(t) = 2h + 2`, giving pure periodicity of `rowProj (2 * h) 3` with
   exact least eventual period `(2 * h + 1) ^ 2 * (h + 1)`.
3. **Odd `n ≥ 3` exclusion (`odd_no_third_at_aligned`)**: for every odd `n ≥ 3` and every aligned
   periodic multiple `Q`, `a_n(Q + 2) ≠ n + 2`.
4. **Even `n ≥ 4`, `3 ∤ n` exclusion (`even_not_div3_no_fourth_at_aligned`)**: for every even
   `n ≥ 4` with `n % 3 ≠ 0` and every aligned periodic multiple `Q`, `a_n(Q + 3) ≠ n + 3`.

All proofs use only `SelfBanningRowsOpeningRunDeparture.Defs` and standard Lean 4 core tactics.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### Private arithmetic and specification helpers -/

private theorem div_eq_of_eq_mul_add {a m q r : Nat} (hr : r < m) (h : a = m * q + r) :
    a / m = q := by
  subst h
  rw [Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mod_eq_of_eq_mul_add {a m q r : Nat} (hr : r < m) (h : a = m * q + r) :
    a % m = r := by
  subst h
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem selfBanningRow_eq_iff (n t v : Nat) (hvn : n ≤ v) :
    selfBanningRow n t = v ↔
      (∀ w : Nat, n ≤ w → w < v → IsBanned (selfBanningRow n) t w) ∧
      ¬ IsBanned (selfBanningRow n) t v := by
  obtain ⟨hge, hnb, hlt⟩ := selfBanningRow_spec n t
  constructor
  · intro h
    subst h
    exact ⟨hlt, hnb⟩
  · rintro ⟨hall, hnv⟩
    rcases Nat.lt_trichotomy (selfBanningRow n t) v with h1 | h2 | h3
    · exact False.elim (hnb (hall (selfBanningRow n t) hge h1))
    · exact h2
    · exact False.elim (hnv (hlt v hvn h3))

private theorem first_symbol_iff_local (n t : Nat) :
    selfBanningRow n t = n ↔ t % (n + 1) = 0 := by
  refine Nat.strongRecOn (motive := fun k => selfBanningRow n k = n ↔ k % (n + 1) = 0) t ?_
  intro k ih
  rw [selfBanningRow_eq_iff n k n (Nat.le_refl n)]
  have hvac : ∀ w : Nat, n ≤ w → w < n → IsBanned (selfBanningRow n) k w := by
    intro w h1 h2; omega
  constructor
  · rintro ⟨_, hnb⟩
    by_cases hmod : k % (n + 1) = 0
    · exact hmod
    · exfalso
      apply hnb
      let s := (n + 1) * (k / (n + 1))
      have hdm : (n + 1) * (k / (n + 1)) + k % (n + 1) = k := Nat.div_add_mod k (n + 1)
      have hlt : k % (n + 1) < n + 1 := Nat.mod_lt k (Nat.succ_pos n)
      have hsk : s < k := by dsimp only [s]; omega
      have hdist : k ≤ s + n := by dsimp only [s]; omega
      have hsmod : s % (n + 1) = 0 := Nat.mul_mod_right (n + 1) (k / (n + 1))
      exact ⟨s, hsk, hdist, (ih s hsk).2 hsmod⟩
  · intro hmod
    refine ⟨hvac, ?_⟩
    rintro ⟨s, hsk, hdist, hval⟩
    have hsmod : s % (n + 1) = 0 := (ih s hsk).1 hval
    have hdm1 : (n + 1) * (s / (n + 1)) + s % (n + 1) = s := Nat.div_add_mod s (n + 1)
    have hdm2 : (n + 1) * (k / (n + 1)) + k % (n + 1) = k := Nat.div_add_mod k (n + 1)
    have hqlt : s / (n + 1) < k / (n + 1) := by
      refine Nat.lt_of_not_ge fun hle => ?_
      have hmul : (n + 1) * (k / (n + 1)) ≤ (n + 1) * (s / (n + 1)) := Nat.mul_le_mul_left _ hle
      omega
    have hmul : (n + 1) * (s / (n + 1) + 1) ≤ (n + 1) * (k / (n + 1)) :=
      Nat.mul_le_mul_left _ hqlt
    have hexp : (n + 1) * (s / (n + 1) + 1) = (n + 1) * (s / (n + 1)) + (n + 1) := Nat.mul_succ _ _
    omega

private theorem isBanned_first_iff_local (n t : Nat) :
    IsBanned (selfBanningRow n) t n ↔ t % (n + 1) ≠ 0 := by
  have h1 : selfBanningRow n t = n ↔ ¬ IsBanned (selfBanningRow n) t n := by
    rw [selfBanningRow_eq_iff n t n (Nat.le_refl n)]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨fun _ h1 h2 => by omega, h⟩
  have h2 := first_symbol_iff_local n t
  by_cases hm : t % (n + 1) = 0
  · constructor
    · intro hb; exact False.elim ((h1.1 (h2.2 hm)) hb)
    · intro hne; exact False.elim (hne hm)
  · constructor
    · intro _; exact hm
    · intro _
      exact Classical.byContradiction fun hnb => hm (h2.1 (h1.2 hnb))

private theorem periodic_add_mul {α : Type} {f : Nat → α} {P : Nat}
    (hper : ∀ t : Nat, f (t + P) = f t) (k t : Nat) :
    f (t + k * P) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : t + (k + 1) * P = (t + k * P) + P := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [heq, hper, ih]

private theorem eventual_add_mul {α : Type} {f : Nat → α} {L T : Nat}
    (hper : ∀ t : Nat, T ≤ t → f (t + L) = f t) (k t : Nat) (ht : T ≤ t) :
    f (t + k * L) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : t + (k + 1) * L = (t + k * L) + L := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [heq, hper (t + k * L) (by omega), ih]

private theorem pure_of_eventual_of_pure {α : Type} {f : Nat → α} {P L T : Nat}
    (hP : 0 < P) (hpure : ∀ t : Nat, f (t + P) = f t)
    (hevent : ∀ t : Nat, T ≤ t → f (t + L) = f t) (t : Nat) :
    f (t + L) = f t := by
  have hge : T ≤ t + T * P := by
    have h1 : T ≤ T * P := Nat.le_mul_of_pos_right T hP
    omega
  calc
    f (t + L) = f ((t + L) + T * P) := (periodic_add_mul hpure T (t + L)).symm
    _ = f ((t + T * P) + L) := by rw [Nat.add_right_comm]
    _ = f (t + T * P) := hevent (t + T * P) hge
    _ = f t := periodic_add_mul hpure T t

private theorem unique_pred_of_open_left {n u v : Nat} (hvn : n ≤ v)
    (hu : selfBanningRow n u = v) (hleft : v < selfBanningRow n (u - 1)) (hu1 : 1 ≤ u) :
    v + 1 ≤ u ∧ selfBanningRow n (u - (v + 1)) = v := by
  have hban : IsBanned (selfBanningRow n) (u - 1) v :=
    (selfBanningRow_spec n (u - 1)).2.2 v hvn hleft
  rcases hban with ⟨s, hslt, hdist, hsval⟩
  have hnb : ¬ IsBanned (selfBanningRow n) u v := by
    rw [← hu]
    exact (selfBanningRow_spec n u).2.1
  have hnotle : ¬ (u ≤ s + v) := by
    intro hle
    exact hnb ⟨s, by omega, hle, hsval⟩
  have heq : s = u - (v + 1) := by omega
  exact ⟨by omega, heq ▸ hsval⟩

private theorem div_lt_of_lt_mul {a b c : Nat} (h : a < c * b) : a / b < c := by
  refine Nat.lt_of_not_ge fun hle => ?_
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hle
  rw [Nat.mul_comm b c] at hmul
  omega

/-! ### Part 1: Exact Symbol 2 Characterization -/

/-- Exact position predicate for symbol `n + 1` in row `n` of OEIS A398589. -/
def isSecondPos (n t : Nat) : Prop :=
  let m := n + 1
  (t / m) % m < n ∧ t % m = 1 + (t / m) % m

/-- Exact characterization of symbol `n + 1` in `selfBanningRow n` for every `n ≥ 1`. -/
theorem second_symbol_iff (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    selfBanningRow n t = n + 1 ↔ isSecondPos n t := by
  let m := n + 1
  have hm : 2 ≤ m := by omega
  refine Nat.strongRecOn (motive := fun k => selfBanningRow n k = n + 1 ↔ isSecondPos n k) t ?_
  intro k ih
  rw [selfBanningRow_eq_iff n k (n + 1) (by omega)]
  have hall_iff : (∀ w : Nat, n ≤ w → w < n + 1 → IsBanned (selfBanningRow n) k w) ↔ k % m ≠ 0 := by
    constructor
    · intro hall
      exact (isBanned_first_iff_local n k).1 (hall n (Nat.le_refl n) (Nat.lt_succ_self n))
    · intro hne w hw1 hw2
      have hwn : w = n := by omega
      rw [hwn]
      exact (isBanned_first_iff_local n k).2 hne
  rw [hall_iff]
  have hban_iff : IsBanned (selfBanningRow n) k (n + 1) ↔
      ∃ s : Nat, s < k ∧ k ≤ s + m ∧ isSecondPos n s := by
    constructor <;> rintro ⟨s, hsk, hdist, hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk).1 hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk).2 hval⟩
  rw [hban_iff]
  let q := k / m
  let r := k % m
  let q' := q % m
  have hdm : m * q + r = k := Nat.div_add_mod k m
  have hrlt : r < m := Nat.mod_lt k (by omega)
  have hq'lt : q' < m := Nat.mod_lt q (by omega)
  have hqdm : m * (q / m) + q' = q := Nat.div_add_mod q m
  constructor
  · rintro ⟨hrne, hnb⟩
    refine Classical.byContradiction fun hnot => hnb ?_
    by_cases hcase : q' < n ∧ 1 + q' < r
    · rcases hcase with ⟨hq'n, hrl⟩
      let s := m * q + (1 + q')
      have hsdiv : s / m = q := div_eq_of_eq_mul_add (by omega) rfl
      have hsmod : s % m = 1 + q' := mod_eq_of_eq_mul_add (by omega) rfl
      refine ⟨s, by dsimp only [s]; omega, by dsimp only [s]; omega, ?_⟩
      change (s / m) % m < n ∧ s % m = 1 + (s / m) % m
      rw [hsdiv, hsmod]
      exact ⟨hq'n, rfl⟩
    · have hrleq' : r ≤ q' := by
        by_cases hqn : q' < n
        · by_cases hreq : r = 1 + q'
          · exact False.elim (hnot ⟨hqn, hreq⟩)
          · omega
        · omega
      have hq'pos : 1 ≤ q' := by omega
      have hqpos : 1 ≤ q := by omega
      let s := m * (q - 1) + q'
      have hsdiv : s / m = q - 1 := div_eq_of_eq_mul_add hq'lt rfl
      have hsmod : s % m = q' := mod_eq_of_eq_mul_add hq'lt rfl
      have hq1mod : (q - 1) % m = q' - 1 :=
        mod_eq_of_eq_mul_add (by omega) (show q - 1 = m * (q / m) + (q' - 1) by omega)
      have hmq : m * q = m * (q - 1) + m := by
        have h1 : q = (q - 1) + 1 := by omega
        conv => lhs; rw [h1, Nat.mul_succ]
      refine ⟨s, by dsimp only [s]; omega, by dsimp only [s]; omega, ?_⟩
      change (s / m) % m < n ∧ s % m = 1 + (s / m) % m
      rw [hsdiv, hsmod, hq1mod]
      omega
  · rintro ⟨hq'n, hreq⟩
    change q' < n at hq'n
    change r = 1 + q' at hreq
    refine ⟨by omega, ?_⟩
    rintro ⟨s, hsk, hdist, hsp⟩
    rcases hsp with ⟨hqs'n, hrs⟩
    let qs := s / m
    let rs := s % m
    change qs % m < n at hqs'n
    change rs = 1 + qs % m at hrs
    have hsdm : m * qs + rs = s := Nat.div_add_mod s m
    have hrslt : rs < m := Nat.mod_lt s (by omega)
    have hqle : qs ≤ q := Nat.div_le_div_right (Nat.le_of_lt hsk)
    by_cases hqeq : qs = q
    · have hreq2 : rs = r := by
        rw [hrs, hreq]
        change 1 + qs % m = 1 + q % m
        rw [hqeq]
      have hmqeq : m * qs = m * q := congrArg (m * ·) hqeq
      omega
    · by_cases hqstep : q = qs + 1
      · have hqsdm : m * (qs / m) + qs % m = qs := Nat.div_add_mod qs m
        have hqmod : q % m = qs % m + 1 :=
          mod_eq_of_eq_mul_add (by omega)
            (show q = m * (qs / m) + (qs % m + 1) by omega)
        have h1 : m * q = m * qs + m := by rw [hqstep, Nat.mul_succ]
        change r = 1 + q % m at hreq
        omega
      · have hqge2 : qs + 2 ≤ q := by omega
        have hmul : m * (qs + 2) ≤ m * q := Nat.mul_le_mul_left m hqge2
        have hexp : m * (qs + 2) = m * qs + m + m := by
          rw [Nat.mul_add, Nat.mul_two, ← Nat.add_assoc]
        omega

private theorem isSecondPos_periodic (n t : Nat) :
    isSecondPos n (t + (n + 1) ^ 2) ↔ isSecondPos n t := by
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  have hsq : (n + 1) ^ 2 = m * m := Nat.pow_two m
  have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
  have hlt : t % m < m := Nat.mod_lt t hm
  have heq : t + (n + 1) ^ 2 = m * (t / m + m) + t % m := by
    calc
      t + (n + 1) ^ 2 = (m * (t / m) + t % m) + m * m := by rw [hdm, hsq]
      _ = m * (t / m) + m * m + t % m := by omega
      _ = m * (t / m + m) + t % m := by rw [← Nat.mul_add]
  have hdiv : (t + (n + 1) ^ 2) / m = t / m + m := div_eq_of_eq_mul_add hlt heq
  have hmod : (t + (n + 1) ^ 2) % m = t % m := mod_eq_of_eq_mul_add hlt heq
  have hqmod : (t / m + m) % m = (t / m) % m := Nat.add_mod_right (t / m) m
  change ((t + (n + 1) ^ 2) / m) % m < n ∧ (t + (n + 1) ^ 2) % m = 1 + ((t + (n + 1) ^ 2) / m) % m ↔
    (t / m) % m < n ∧ t % m = 1 + (t / m) % m
  rw [hdiv, hmod, hqmod]

/-- Pure periodicity of the 2-symbol projection `rowProj n 2` with period `(n + 1) ^ 2`. -/
theorem rowProj_two_periodic (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    rowProj n 2 (t + (n + 1) ^ 2) = rowProj n 2 t := by
  have h0 : selfBanningRow n (t + (n + 1) ^ 2) = n ↔ selfBanningRow n t = n := by
    rw [first_symbol_iff_local, first_symbol_iff_local]
    rw [Nat.pow_two, Nat.add_mul_mod_self_left]
  have h1 : selfBanningRow n (t + (n + 1) ^ 2) = n + 1 ↔ selfBanningRow n t = n + 1 := by
    rw [second_symbol_iff n hn, second_symbol_iff n hn]
    exact isSecondPos_periodic n t
  unfold rowProj
  have hge1 : n ≤ selfBanningRow n t := (selfBanningRow_spec n t).1
  have hge2 : n ≤ selfBanningRow n (t + (n + 1) ^ 2) := (selfBanningRow_spec n (t + (n + 1) ^ 2)).1
  by_cases ha0 : selfBanningRow n t = n
  · rw [ha0, h0.2 ha0]
  · by_cases ha1 : selfBanningRow n t = n + 1
    · rw [ha1, h1.2 ha1]
    · have hb0 : selfBanningRow n (t + (n + 1) ^ 2) ≠ n := fun hb => ha0 (h0.1 hb)
      have hb1 : selfBanningRow n (t + (n + 1) ^ 2) ≠ n + 1 := fun hb => ha1 (h1.1 hb)
      have hna : ¬ (selfBanningRow n t < n + 2) := by omega
      have hnb : ¬ (selfBanningRow n (t + (n + 1) ^ 2) < n + 2) := by omega
      simp only [hna, hnb, ↓reduceIte]

private theorem rowProj_two_period_dvd (n : Nat) (hn : 1 ≤ n) (L : Nat)
    (hL : IsEventualPeriod (rowProj n 2) L) :
    (n + 1) ^ 2 ∣ L := by
  let m := n + 1
  have hm : 2 ≤ m := by omega
  have hPpos : 0 < m ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (by omega) (by omega)
  rcases hL with ⟨T, hLpos, hper⟩
  have hpure : ∀ t : Nat, rowProj n 2 (t + L) = rowProj n 2 t :=
    pure_of_eventual_of_pure hPpos (rowProj_two_periodic n hn) hper
  have hval0 : selfBanningRow n 0 = n := (first_symbol_iff_local n 0).2 (Nat.zero_mod m)
  have hp0 : rowProj n 2 0 = n := by
    unfold rowProj
    rw [hval0]
    simp
  have hpL : rowProj n 2 L = n := by
    simpa [hp0] using hpure 0
  have haL : selfBanningRow n L = n := by
    unfold rowProj at hpL
    split at hpL
    · exact hpL
    · omega
  have hLm : L % m = 0 := (first_symbol_iff_local n L).1 haL
  let q := L / m
  have hLq : L = m * q := by
    dsimp only [q]
    have hdm := Nat.div_add_mod L m
    omega
  have his1 : isSecondPos n 1 := by
    change (1 / m) % m < n ∧ 1 % m = 1 + (1 / m) % m
    rw [Nat.div_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 1 < m), Nat.zero_mod]
    omega
  have hval1 : selfBanningRow n 1 = n + 1 := (second_symbol_iff n hn 1).2 his1
  have hp1 : rowProj n 2 1 = n + 1 := by
    unfold rowProj
    rw [hval1]
    simp
  have hp1L : rowProj n 2 (1 + L) = n + 1 := by
    simpa [hp1] using hpure 1
  have ha1L : selfBanningRow n (1 + L) = n + 1 := by
    unfold rowProj at hp1L
    split at hp1L
    · exact hp1L
    · omega
  have his1L : isSecondPos n (1 + L) := (second_symbol_iff n hn (1 + L)).1 ha1L
  have h1Ldecomp : 1 + L = m * q + 1 := by omega
  have h1Ldiv : (1 + L) / m = q := div_eq_of_eq_mul_add (by omega : 1 < m) h1Ldecomp
  have h1Lmod : (1 + L) % m = 1 := mod_eq_of_eq_mul_add (by omega : 1 < m) h1Ldecomp
  have hqm : q % m = 0 := by
    rcases his1L with ⟨_, heq⟩
    change (1 + L) % m = 1 + ((1 + L) / m) % m at heq
    rw [h1Ldiv, h1Lmod] at heq
    omega
  have hqeq : q = m * (q / m) := by
    have hdm := Nat.div_add_mod q m
    omega
  refine ⟨q / m, ?_⟩
  rw [hLq, Nat.pow_two, Nat.mul_assoc, ← hqeq]

/-- Exact least eventual period of `rowProj n 2` is `(n + 1) ^ 2`. -/
theorem rowProj_two_least_period (n : Nat) (hn : 1 ≤ n) :
    IsLeastEventualPeriod (rowProj n 2) ((n + 1) ^ 2) := by
  have hPpos : 0 < (n + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  refine ⟨⟨0, hPpos, fun t _ => rowProj_two_periodic n hn t⟩, ?_⟩
  intro L' hL'
  have hdvd : (n + 1) ^ 2 ∣ L' := rowProj_two_period_dvd n hn L' hL'
  rcases hL' with ⟨_, hL'pos, _⟩
  exact Nat.le_of_dvd hL'pos hdvd

/-! ### Part 2: Exact Symbol 3 Characterization for Even `n = 2 * h` -/

/-- Exact position predicate for symbol `2 * h + 2` in row `2 * h` (`h ≥ 1`) of OEIS A398589. -/
def isThirdPos (h t : Nat) : Prop :=
  let m := 2 * h + 1
  let h1 := h + 1
  let q := t / m
  let r := t % m
  let qR := q % (m * h1)
  let b := qR / h1
  let j := qR % h1
  j < h ∧ r = 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0

private theorem row_mod_from_bj (h q : Nat) :
    let m := 2 * h + 1
    let h1 := h + 1
    let qR := q % (m * h1)
    let b := qR / h1
    let j := qR % h1
    let k := b / 2
    if b % 2 = 0 then
      q % m = k + j
    else if k + j < h then
      q % m = k + h + 1 + j
    else
      q % m = k + j - h := by
  intro m h1 qR b j k
  have hmpos : 0 < m := by omega
  have hh1pos : 0 < h1 := by omega
  have hRpos : 0 < m * h1 := Nat.mul_pos hmpos hh1pos
  have hqRlt : qR < m * h1 := Nat.mod_lt q hRpos
  have hblt : b < m := div_lt_of_lt_mul hqRlt
  have hjlt : j < h1 := Nat.mod_lt qR hh1pos
  have hqdm : (m * h1) * (q / (m * h1)) + qR = q := Nat.div_add_mod q (m * h1)
  have hqRdm : h1 * b + j = qR := Nat.div_add_mod qR h1
  have hqmod_eq : q % m = qR % m := by
    have h1eq : q = m * (h1 * (q / (m * h1)) + qR / m) + qR % m := by
      have h2 := Nat.div_add_mod qR m
      have h3 : (m * h1) * (q / (m * h1)) = m * (h1 * (q / (m * h1))) := Nat.mul_assoc _ _ _
      rw [Nat.mul_add, ← h3]
      omega
    exact mod_eq_of_eq_mul_add (Nat.mod_lt qR hmpos) h1eq
  rw [hqmod_eq]
  split
  · rename_i heven
    have hb2 : b = 2 * k := by dsimp only [k]; omega
    have hqReq : qR = m * k + (k + j) := by
      have hstep : h1 * (2 * k) = m * k + k := by
        have h1s : (h + 1) * (2 * k) = (2 * h + 2) * k := by
          rw [← Nat.mul_assoc, Nat.mul_comm (h + 1) 2]
          have : 2 * (h + 1) = 2 * h + 2 := by omega
          rw [this]
        have h2s : (2 * h + 2) * k = (2 * h + 1) * k + k := by
          have : 2 * h + 2 = (2 * h + 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        exact h1s.trans h2s
      rw [hb2, hstep] at hqRdm
      omega
    exact mod_eq_of_eq_mul_add (by omega) hqReq
  · rename_i hodd
    have hb2 : b = 2 * k + 1 := by dsimp only [k]; omega
    have hqReq : qR = m * k + (k + h + 1 + j) := by
      have hstep : h1 * (2 * k + 1) = m * k + k + h + 1 := by
        rw [Nat.mul_add, Nat.mul_one]
        have h1s : (h + 1) * (2 * k) = (2 * h + 2) * k := by
          rw [← Nat.mul_assoc, Nat.mul_comm (h + 1) 2]
          have : 2 * (h + 1) = 2 * h + 2 := by omega
          rw [this]
        have h2s : (2 * h + 2) * k = (2 * h + 1) * k + k := by
          have : 2 * h + 2 = (2 * h + 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        dsimp only [h1, m]
        omega
      rw [hb2, hstep] at hqRdm
      omega
    split
    · rename_i hlt
      exact mod_eq_of_eq_mul_add (by omega) hqReq
    · rename_i hge
      have hqReq2 : qR = m * (k + 1) + (k + j - h) := by
        rw [Nat.mul_succ]
        omega
      exact mod_eq_of_eq_mul_add (by omega) hqReq2

private theorem isThirdPos_disjoint (h : Nat) (hh : 1 ≤ h) (t : Nat) (ht : isThirdPos h t) :
    t % (2 * h + 1) ≠ 0 ∧ ¬ isSecondPos (2 * h) t := by
  let m := 2 * h + 1
  let h1 := h + 1
  let q := t / m
  let r := t % m
  let qR := q % (m * h1)
  let b := qR / h1
  let j := qR % h1
  rcases ht with ⟨hjh, hreq⟩
  change j < h at hjh
  change r = 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0 at hreq
  have hrne : r ≠ 0 := by omega
  refine ⟨hrne, ?_⟩
  rintro ⟨hqn, hr2⟩
  change q % m < 2 * h at hqn
  change r = 1 + q % m at hr2
  have hmod := row_mod_from_bj h q
  change (if b % 2 = 0 then q % m = b / 2 + j
    else if b / 2 + j < h then q % m = b / 2 + h + 1 + j else q % m = b / 2 + j - h) at hmod
  have hRpos : 0 < m * h1 := Nat.mul_pos (by omega) (by omega)
  have hqRlt : qR < m * h1 := Nat.mod_lt q hRpos
  have hblt : b < m := div_lt_of_lt_mul hqRlt
  have hbdiv : 2 * (b / 2) + b % 2 = b := Nat.div_add_mod b 2
  by_cases hbeven : b % 2 = 0
  · simp only [hbeven, ↓reduceIte] at hmod
    split at hreq <;> omega
  · simp only [hbeven, ↓reduceIte, false_and] at hmod hreq
    split at hmod <;> omega

private theorem isThirdPos_spacing (h : Nat) (hh : 1 ≤ h) (s t : Nat)
    (hs : isThirdPos h s) (ht : isThirdPos h t) (hst : s < t) :
    s + (2 * h + 2) < t := by
  let m := 2 * h + 1
  let h1 := h + 1
  let R := m * h1
  let qs := s / m
  let rs := s % m
  let q := t / m
  let r := t % m
  have hsdm : m * qs + rs = s := Nat.div_add_mod s m
  have htdm : m * q + r = t := Nat.div_add_mod t m
  have hrslt : rs < m := Nat.mod_lt s (by omega)
  have hrlt : r < m := Nat.mod_lt t (by omega)
  have hrsne : rs ≠ 0 := (isThirdPos_disjoint h hh s hs).1
  have hrne : r ≠ 0 := (isThirdPos_disjoint h hh t ht).1
  have hqle : qs ≤ q := Nat.div_le_div_right (Nat.le_of_lt hst)
  by_cases hqeq : qs = q
  · rcases hs with ⟨_, hrs⟩
    rcases ht with ⟨_, hr⟩
    change rs = 1 + 2 * ((qs % R) % h1) +
      (if (qs % R) / h1 % 2 = 0 ∧ (qs % R) / h1 ≤ 2 * ((qs % R) % h1) then 1 else 0) at hrs
    change r = 1 + 2 * ((q % R) % h1) +
      (if (q % R) / h1 % 2 = 0 ∧ (q % R) / h1 ≤ 2 * ((q % R) % h1) then 1 else 0) at hr
    have hrseq : rs = r := by rw [hrs, hr, hqeq]
    have hmqeq : m * qs = m * q := congrArg (m * ·) hqeq
    omega
  · by_cases hqstep : q = qs + 1
    · rcases hs with ⟨hjs, hrs⟩
      rcases ht with ⟨hj, hr⟩
      let qRs := qs % R
      let bs := qRs / h1
      let js := qRs % h1
      change js < h at hjs
      have hRpos : 0 < R := Nat.mul_pos (by omega) (by omega)
      have hqRslt : qRs < R := Nat.mod_lt qs hRpos
      have hqRsdm : h1 * bs + js = qRs := Nat.div_add_mod qRs h1
      have hqsRdm : R * (qs / R) + qRs = qs := Nat.div_add_mod qs R
      have hbslt : bs < m := div_lt_of_lt_mul hqRslt
      have hqRs1lt : qRs + 1 < R := by
        have hmul : h1 * (bs + 1) ≤ h1 * m := Nat.mul_le_mul_left h1 hbslt
        rw [Nat.mul_succ, Nat.mul_comm h1 m] at hmul
        dsimp only [R]
        omega
      have hqReq : q % R = qRs + 1 :=
        mod_eq_of_eq_mul_add hqRs1lt (show q = R * (qs / R) + (qRs + 1) by omega)
      have hqRdecomp : q % R = h1 * bs + (js + 1) := by rw [hqReq]; omega
      have hbeq : (q % R) / h1 = bs := div_eq_of_eq_mul_add (by omega : js + 1 < h1) hqRdecomp
      have hjeq : (q % R) % h1 = js + 1 := mod_eq_of_eq_mul_add (by omega : js + 1 < h1) hqRdecomp
      change rs = 1 + 2 * js + (if bs % 2 = 0 ∧ bs ≤ 2 * js then 1 else 0) at hrs
      change r = 1 + 2 * ((q % R) % h1) +
        (if (q % R) / h1 % 2 = 0 ∧ (q % R) / h1 ≤ 2 * ((q % R) % h1) then 1 else 0) at hr
      rw [hbeq, hjeq] at hr
      have hmq : m * q = m * qs + m := by rw [hqstep, Nat.mul_succ]
      split at hrs <;> split at hr <;> omega
    · have hqge2 : qs + 2 ≤ q := by omega
      have hmul : m * (qs + 2) ≤ m * q := Nat.mul_le_mul_left m hqge2
      have hexp : m * (qs + 2) = m * qs + m + m := by
        rw [Nat.mul_add, Nat.mul_two, ← Nat.add_assoc]
      omega

private theorem isThirdPos_covering (h : Nat) (hh : 1 ≤ h) (t : Nat)
    (ht1 : t % (2 * h + 1) ≠ 0) (ht2 : ¬ isSecondPos (2 * h) t) (ht3 : ¬ isThirdPos h t) :
    ∃ s : Nat, s < t ∧ t ≤ s + (2 * h + 2) ∧ isThirdPos h s := by
  let m := 2 * h + 1
  let h1 := h + 1
  let R := m * h1
  let q := t / m
  let r := t % m
  let qR := q % R
  let b := qR / h1
  let j := qR % h1
  have hrne : r ≠ 0 := ht1
  have hRpos : 0 < R := Nat.mul_pos (by omega) (by omega)
  have hdm : m * q + r = t := Nat.div_add_mod t m
  have hrlt : r < m := Nat.mod_lt t (by omega)
  have hqRlt : qR < R := Nat.mod_lt q hRpos
  have hjlt : j < h1 := Nat.mod_lt qR (by omega)
  have hqRdm : h1 * b + j = qR := Nat.div_add_mod qR h1
  have hqRdiv : R * (q / R) + qR = q := Nat.div_add_mod q R
  have hblt : b < m := div_lt_of_lt_mul hqRlt
  by_cases hjh : j < h
  · let r3 := 1 + 2 * j + if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0
    have hr3lt : r3 < m := by
      dsimp only [r3]
      split <;> omega
    have hrne3 : r ≠ r3 := fun heq => ht3 ⟨hjh, heq⟩
    by_cases hgt : r3 < r
    · let s := m * q + r3
      have hsdiv : s / m = q := div_eq_of_eq_mul_add hr3lt rfl
      have hsmod : s % m = r3 := mod_eq_of_eq_mul_add hr3lt rfl
      refine ⟨s, by dsimp only [s]; omega, by dsimp only [s]; omega, ?_⟩
      change ((s / m) % R) % h1 < h ∧
        s % m = 1 + 2 * (((s / m) % R) % h1) +
          (if ((s / m) % R) / h1 % 2 = 0 ∧ ((s / m) % R) / h1 ≤ 2 * (((s / m) % R) % h1) then 1 else 0)
      rw [hsdiv, hsmod]
      exact ⟨hjh, rfl⟩
    · have hrlt3 : r < r3 := by omega
      by_cases hj0 : j = 0
      · exfalso
        have hbe0 : b = 0 := by
          dsimp only [r3] at hrlt3
          rw [hj0] at hrlt3
          by_cases hcond : b % 2 = 0 ∧ b ≤ 2 * 0
          · exact Nat.le_zero.mp hcond.2
          · simp only [hcond, ↓reduceIte] at hrlt3
            omega
        have hr1 : r = 1 := by
          dsimp only [r3] at hrlt3
          rw [hj0, hbe0] at hrlt3
          simp at hrlt3
          omega
        have hmod := row_mod_from_bj h q
        change (if b % 2 = 0 then q % m = b / 2 + j
          else if b / 2 + j < h then q % m = b / 2 + h + 1 + j else q % m = b / 2 + j - h) at hmod
        have hqm0 : q % m = 0 := by
          have hbe : b % 2 = 0 := by omega
          simp only [hbe, ↓reduceIte] at hmod
          omega
        apply ht2
        change q % m < 2 * h ∧ r = 1 + q % m
        omega
      · have hjpos : 1 ≤ j := by omega
        have hqpos : 1 ≤ q := by omega
        have hq1R : (q - 1) % R = qR - 1 :=
          mod_eq_of_eq_mul_add (by omega) (show q - 1 = R * (q / R) + (qR - 1) by omega)
        have hq1Rdec : (q - 1) % R = h1 * b + (j - 1) := by rw [hq1R]; omega
        have hq1b : ((q - 1) % R) / h1 = b := div_eq_of_eq_mul_add (by omega : j - 1 < h1) hq1Rdec
        have hq1j : ((q - 1) % R) % h1 = j - 1 := mod_eq_of_eq_mul_add (by omega : j - 1 < h1) hq1Rdec
        let r3prev := 1 + 2 * (j - 1) + if b % 2 = 0 ∧ b ≤ 2 * (j - 1) then 1 else 0
        have hr3plt : r3prev < m := by
          dsimp only [r3prev]
          split <;> omega
        have hrle : r ≤ r3prev + 1 := by
          by_cases hjump : b % 2 = 0 ∧ b = 2 * j
          · have hmod := row_mod_from_bj h q
            change (if b % 2 = 0 then q % m = b / 2 + j
              else if b / 2 + j < h then q % m = b / 2 + h + 1 + j else q % m = b / 2 + j - h) at hmod
            have hqm : q % m = 2 * j := by
              simp only [hjump.1, ↓reduceIte] at hmod
              omega
            have hrne2 : r ≠ 2 * j + 1 := by
              intro hreq
              apply ht2
              change q % m < 2 * h ∧ r = 1 + q % m
              omega
            dsimp only [r3, r3prev] at hrlt3 ⊢
            split at hrlt3 <;> split <;> omega
          · dsimp only [r3, r3prev] at hrlt3 ⊢
            split at hrlt3 <;> split <;> omega
        let s := m * (q - 1) + r3prev
        have hsdiv : s / m = q - 1 := div_eq_of_eq_mul_add hr3plt rfl
        have hsmod : s % m = r3prev := mod_eq_of_eq_mul_add hr3plt rfl
        have hmq : m * q = m * (q - 1) + m := by
          have hqeq1 : q = (q - 1) + 1 := by omega
          conv => lhs; rw [hqeq1, Nat.mul_succ]
        refine ⟨s, by dsimp only [s]; omega, by dsimp only [s]; omega, ?_⟩
        change ((s / m) % R) % h1 < h ∧
          s % m = 1 + 2 * (((s / m) % R) % h1) +
            (if ((s / m) % R) / h1 % 2 = 0 ∧ ((s / m) % R) / h1 ≤ 2 * (((s / m) % R) % h1) then 1 else 0)
        rw [hsdiv, hsmod, hq1b, hq1j]
        exact ⟨by omega, rfl⟩
  · have hjeh : j = h := by omega
    have hqpos : 1 ≤ q := by omega
    have hq1R : (q - 1) % R = qR - 1 :=
      mod_eq_of_eq_mul_add (by omega) (show q - 1 = R * (q / R) + (qR - 1) by omega)
    have hq1Rdec : (q - 1) % R = h1 * b + (h - 1) := by rw [hq1R]; omega
    have hq1b : ((q - 1) % R) / h1 = b := div_eq_of_eq_mul_add (by omega : h - 1 < h1) hq1Rdec
    have hq1j : ((q - 1) % R) % h1 = h - 1 := mod_eq_of_eq_mul_add (by omega : h - 1 < h1) hq1Rdec
    let r3prev := 1 + 2 * (h - 1) + if b % 2 = 0 ∧ b ≤ 2 * (h - 1) then 1 else 0
    have hr3plt : r3prev < m := by
      dsimp only [r3prev]
      split <;> omega
    have hr3pge : 2 * h - 1 ≤ r3prev := by
      dsimp only [r3prev]
      split <;> omega
    let s := m * (q - 1) + r3prev
    have hsdiv : s / m = q - 1 := div_eq_of_eq_mul_add hr3plt rfl
    have hsmod : s % m = r3prev := mod_eq_of_eq_mul_add hr3plt rfl
    have hmq : m * q = m * (q - 1) + m := by
      have hqeq1 : q = (q - 1) + 1 := by omega
      conv => lhs; rw [hqeq1, Nat.mul_succ]
    refine ⟨s, by dsimp only [s]; omega, by dsimp only [s]; omega, ?_⟩
    change ((s / m) % R) % h1 < h ∧
      s % m = 1 + 2 * (((s / m) % R) % h1) +
        (if ((s / m) % R) / h1 % 2 = 0 ∧ ((s / m) % R) / h1 ≤ 2 * (((s / m) % R) % h1) then 1 else 0)
    rw [hsdiv, hsmod, hq1b, hq1j]
    exact ⟨by omega, rfl⟩

/-- Exact characterization of symbol `2 * h + 2` in `selfBanningRow (2 * h)` for every `h ≥ 1`. -/
theorem third_symbol_iff (h : Nat) (hh : 1 ≤ h) (t : Nat) :
    selfBanningRow (2 * h) t = 2 * h + 2 ↔ isThirdPos h t := by
  let n := 2 * h
  have hn : 1 ≤ n := by omega
  refine Nat.strongRecOn (motive := fun k => selfBanningRow n k = n + 2 ↔ isThirdPos h k) t ?_
  intro k ih
  rw [selfBanningRow_eq_iff n k (n + 2) (by omega)]
  have hall_iff : (∀ w : Nat, n ≤ w → w < n + 2 → IsBanned (selfBanningRow n) k w) ↔
      k % (n + 1) ≠ 0 ∧ ¬ isSecondPos n k := by
    constructor
    · intro hall
      have h1 : k % (n + 1) ≠ 0 :=
        (isBanned_first_iff_local n k).1 (hall n (Nat.le_refl n) (by omega))
      have h2 : IsBanned (selfBanningRow n) k (n + 1) :=
        hall (n + 1) (by omega) (by omega)
      refine ⟨h1, ?_⟩
      intro hsec
      have heq : selfBanningRow n k = n + 1 := (second_symbol_iff n hn k).2 hsec
      exact ((selfBanningRow_eq_iff n k (n + 1) (by omega)).1 heq).2 h2
    · rintro ⟨h1, h2⟩ w hw1 hw2
      by_cases hwn : w = n
      · subst hwn
        exact (isBanned_first_iff_local n k).2 h1
      · have hwn1 : w = n + 1 := by omega
        subst hwn1
        refine Classical.byContradiction fun hnb => ?_
        have heq : selfBanningRow n k = n + 1 := by
          rw [selfBanningRow_eq_iff n k (n + 1) (by omega)]
          refine ⟨fun u hu1 hu2 => ?_, hnb⟩
          have hun : u = n := by omega
          subst hun
          exact (isBanned_first_iff_local n k).2 h1
        exact h2 ((second_symbol_iff n hn k).1 heq)
  rw [hall_iff]
  have hban_iff : IsBanned (selfBanningRow n) k (n + 2) ↔
      ∃ s : Nat, s < k ∧ k ≤ s + (n + 2) ∧ isThirdPos h s := by
    constructor <;> rintro ⟨s, hsk, hdist, hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk).1 hval⟩
    · exact ⟨s, hsk, hdist, (ih s hsk).2 hval⟩
  rw [hban_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnb⟩
    exact Classical.byContradiction fun h3 => hnb (isThirdPos_covering h hh k h1 h2 h3)
  · intro ht
    refine ⟨isThirdPos_disjoint h hh k ht, ?_⟩
    rintro ⟨s, hsk, hdist, hs⟩
    have hsp := isThirdPos_spacing h hh s k hs ht hsk
    omega

private theorem isThirdPos_periodic (h t : Nat) :
    isThirdPos h (t + (2 * h + 1) ^ 2 * (h + 1)) ↔ isThirdPos h t := by
  let m := 2 * h + 1
  let h1 := h + 1
  let R := m * h1
  have hm : 0 < m := by omega
  have hPeq : (2 * h + 1) ^ 2 * (h + 1) = m * R := by
    rw [Nat.pow_two, Nat.mul_assoc]
  have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
  have hlt : t % m < m := Nat.mod_lt t hm
  have heq : t + (2 * h + 1) ^ 2 * (h + 1) = m * (t / m + R) + t % m := by
    calc
      t + (2 * h + 1) ^ 2 * (h + 1) = (m * (t / m) + t % m) + m * R := by rw [hdm, hPeq]
      _ = m * (t / m) + m * R + t % m := by omega
      _ = m * (t / m + R) + t % m := by rw [Nat.mul_add]
  have hdiv : (t + (2 * h + 1) ^ 2 * (h + 1)) / m = t / m + R := div_eq_of_eq_mul_add hlt heq
  have hmod : (t + (2 * h + 1) ^ 2 * (h + 1)) % m = t % m := mod_eq_of_eq_mul_add hlt heq
  have hqR : (t / m + R) % R = (t / m) % R := Nat.add_mod_right (t / m) R
  change ((((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % R) % h1 < h ∧
      (t + (2 * h + 1) ^ 2 * (h + 1)) % m =
        1 + 2 * ((((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % R) % h1) +
        (if (((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % R) / h1 % 2 = 0 ∧
            (((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % R) / h1 ≤
              2 * ((((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % R) % h1)
         then 1 else 0)) ↔
      (((t / m) % R) % h1 < h ∧
      t % m =
        1 + 2 * (((t / m) % R) % h1) +
        (if ((t / m) % R) / h1 % 2 = 0 ∧ ((t / m) % R) / h1 ≤ 2 * (((t / m) % R) % h1)
         then 1 else 0))
  rw [hdiv, hmod, hqR]

/-- Pure periodicity of the 3-symbol projection `rowProj (2 * h) 3` with period
`(2 * h + 1) ^ 2 * (h + 1)`. -/
theorem rowProj_three_periodic (h : Nat) (hh : 1 ≤ h) (t : Nat) :
    rowProj (2 * h) 3 (t + (2 * h + 1) ^ 2 * (h + 1)) = rowProj (2 * h) 3 t := by
  let n := 2 * h
  let m := 2 * h + 1
  have hn : 1 ≤ n := by omega
  have hPeq : (2 * h + 1) ^ 2 * (h + 1) = m * (m * (h + 1)) := by
    rw [Nat.pow_two, Nat.mul_assoc]
  have h0 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) = n ↔ selfBanningRow n t = n := by
    rw [first_symbol_iff_local, first_symbol_iff_local, hPeq, Nat.add_mul_mod_self_left]
  have h1 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) = n + 1 ↔
      selfBanningRow n t = n + 1 := by
    rw [second_symbol_iff n hn, second_symbol_iff n hn]
    have hdm : m * (t / m) + t % m = t := Nat.div_add_mod t m
    have hlt : t % m < m := Nat.mod_lt t (by omega)
    have heq : t + (2 * h + 1) ^ 2 * (h + 1) = m * (t / m + m * (h + 1)) + t % m := by
      calc
        t + (2 * h + 1) ^ 2 * (h + 1) = (m * (t / m) + t % m) + m * (m * (h + 1)) := by
          rw [hdm, hPeq]
        _ = m * (t / m) + m * (m * (h + 1)) + t % m := by omega
        _ = m * (t / m + m * (h + 1)) + t % m := by rw [← Nat.mul_add]
    have hdiv : (t + (2 * h + 1) ^ 2 * (h + 1)) / m = t / m + m * (h + 1) :=
      div_eq_of_eq_mul_add hlt heq
    have hmod : (t + (2 * h + 1) ^ 2 * (h + 1)) % m = t % m :=
      mod_eq_of_eq_mul_add hlt heq
    have hqmod : (t / m + m * (h + 1)) % m = (t / m) % m := Nat.add_mul_mod_self_left _ _ _
    change ((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % m < n ∧
        (t + (2 * h + 1) ^ 2 * (h + 1)) % m = 1 + ((t + (2 * h + 1) ^ 2 * (h + 1)) / m) % m ↔
      (t / m) % m < n ∧ t % m = 1 + (t / m) % m
    rw [hdiv, hmod, hqmod]
  have h2 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) = n + 2 ↔
      selfBanningRow n t = n + 2 := by
    rw [third_symbol_iff h hh, third_symbol_iff h hh]
    exact isThirdPos_periodic h t
  unfold rowProj
  have hge1 : n ≤ selfBanningRow n t := (selfBanningRow_spec n t).1
  have hge2 : n ≤ selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) :=
    (selfBanningRow_spec n (t + (2 * h + 1) ^ 2 * (h + 1))).1
  by_cases ha0 : selfBanningRow n t = n
  · rw [ha0, h0.2 ha0]
  · by_cases ha1 : selfBanningRow n t = n + 1
    · rw [ha1, h1.2 ha1]
    · by_cases ha2 : selfBanningRow n t = n + 2
      · rw [ha2, h2.2 ha2]
      · have hb0 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) ≠ n := fun hb => ha0 (h0.1 hb)
        have hb1 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) ≠ n + 1 := fun hb => ha1 (h1.1 hb)
        have hb2 : selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) ≠ n + 2 := fun hb => ha2 (h2.1 hb)
        have hna : ¬ (selfBanningRow (2 * h) t < 2 * h + 3) := by
          change ¬ (selfBanningRow n t < n + 3)
          omega
        have hnb : ¬ (selfBanningRow (2 * h) (t + (2 * h + 1) ^ 2 * (h + 1)) < 2 * h + 3) := by
          change ¬ (selfBanningRow n (t + (2 * h + 1) ^ 2 * (h + 1)) < n + 3)
          omega
        simp only [hna, hnb, ↓reduceIte]

private theorem rowProj_three_period_dvd (h : Nat) (hh : 1 ≤ h) (L : Nat)
    (hL : IsEventualPeriod (rowProj (2 * h) 3) L) :
    (2 * h + 1) ^ 2 * (h + 1) ∣ L := by
  let n := 2 * h
  let m := 2 * h + 1
  let h1 := h + 1
  let R := m * h1
  let P := m ^ 2 * h1
  have hm : 3 ≤ m := by omega
  have hPpos : 0 < P := by
    dsimp only [P]
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rcases hL with ⟨T, hLpos, hper⟩
  have hpure : ∀ t : Nat, rowProj n 3 (t + L) = rowProj n 3 t :=
    pure_of_eventual_of_pure hPpos (rowProj_three_periodic h hh) hper
  have hval0 : selfBanningRow n 0 = n := (first_symbol_iff_local n 0).2 (Nat.zero_mod m)
  have hp0 : rowProj n 3 0 = n := by
    unfold rowProj
    rw [hval0]
    simp
  have hpL : rowProj n 3 L = n := by
    simpa [hp0] using hpure 0
  have haL : selfBanningRow n L = n := by
    unfold rowProj at hpL
    split at hpL
    · exact hpL
    · omega
  have hLm : L % m = 0 := (first_symbol_iff_local n L).1 haL
  let q := L / m
  have hLq : L = m * q := by
    dsimp only [q]
    have hdm := Nat.div_add_mod L m
    omega
  have his2 : isThirdPos h 2 := by
    have h2div : 2 / m = 0 := Nat.div_eq_of_lt (by omega)
    have h2mod : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    change ((2 / m) % R) % h1 < h ∧
      2 % m = 1 + 2 * (((2 / m) % R) % h1) +
        (if ((2 / m) % R) / h1 % 2 = 0 ∧ ((2 / m) % R) / h1 ≤ 2 * (((2 / m) % R) % h1) then 1 else 0)
    rw [h2div, h2mod, Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
    simp
    omega
  have hval2 : selfBanningRow n 2 = n + 2 := (third_symbol_iff h hh 2).2 his2
  have hp2 : rowProj n 3 2 = n + 2 := by
    unfold rowProj
    rw [hval2]
    simp
  have hp2L : rowProj n 3 (2 + L) = n + 2 := by
    simpa [hp2] using hpure 2
  have ha2L : selfBanningRow n (2 + L) = n + 2 := by
    unfold rowProj at hp2L
    split at hp2L
    · exact hp2L
    · omega
  have his2L : isThirdPos h (2 + L) := (third_symbol_iff h hh (2 + L)).1 ha2L
  have h2Ldecomp : 2 + L = m * q + 2 := by omega
  have h2Ldiv : (2 + L) / m = q := div_eq_of_eq_mul_add (by omega : 2 < m) h2Ldecomp
  have h2Lmod : (2 + L) % m = 2 := mod_eq_of_eq_mul_add (by omega : 2 < m) h2Ldecomp
  have hqR0 : q % R = 0 := by
    rcases his2L with ⟨_, heq⟩
    change (2 + L) % m = 1 + 2 * ((((2 + L) / m) % R) % h1) +
      (if (((2 + L) / m) % R) / h1 % 2 = 0 ∧
          (((2 + L) / m) % R) / h1 ≤ 2 * ((((2 + L) / m) % R) % h1)
       then 1 else 0) at heq
    rw [h2Ldiv, h2Lmod] at heq
    let qR := q % R
    let b := qR / h1
    let j := qR % h1
    change 2 = 1 + 2 * j + (if b % 2 = 0 ∧ b ≤ 2 * j then 1 else 0) at heq
    have hdm : h1 * b + j = qR := Nat.div_add_mod qR h1
    have hj0 : j = 0 := by
      split at heq <;> omega
    have hb0 : b = 0 := by
      rw [hj0] at heq
      by_cases hcond : b % 2 = 0 ∧ b ≤ 2 * 0
      · exact Nat.le_zero.mp hcond.2
      · simp only [hcond, ↓reduceIte] at heq
        omega
    rw [hb0, hj0, Nat.mul_zero, Nat.add_zero] at hdm
    exact hdm.symm
  have hqeq : q = R * (q / R) := by
    have hdm := Nat.div_add_mod q R
    omega
  refine ⟨q / R, ?_⟩
  change L = P * (q / R)
  have hPeq : P = m * R := by
    dsimp only [P, R]
    rw [Nat.pow_two, Nat.mul_assoc]
  rw [hLq, hPeq, Nat.mul_assoc, ← hqeq]

/-- Exact least eventual period of `rowProj (2 * h) 3` is `(2 * h + 1) ^ 2 * (h + 1)`. -/
theorem rowProj_three_least_period (h : Nat) (hh : 1 ≤ h) :
    IsLeastEventualPeriod (rowProj (2 * h) 3) ((2 * h + 1) ^ 2 * (h + 1)) := by
  have hPpos : 0 < (2 * h + 1) ^ 2 * (h + 1) := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨⟨0, hPpos, fun t _ => rowProj_three_periodic h hh t⟩, ?_⟩
  intro L' hL'
  have hdvd : (2 * h + 1) ^ 2 * (h + 1) ∣ L' := rowProj_three_period_dvd h hh L' hL'
  rcases hL' with ⟨_, hL'pos, _⟩
  exact Nat.le_of_dvd hL'pos hdvd

/-! ### Part 3: Odd `n ≥ 3` Backward Chain Exclusion (Proposition 3.2) -/

/-- For every odd `n ≥ 3` and every aligned periodic multiple `Q`, `a_n(Q + 2) ≠ n + 2`. -/
theorem odd_no_third_at_aligned (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (Q : Nat)
    (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + 2) ≠ n + 2 := by
  intro hval
  let m := n + 1
  let h := m / 2
  have hh : 2 ≤ h := by omega
  have hm2h : m = 2 * h := by omega
  let d3 := m + 2
  rcases hQ with ⟨L, _, hLQ, hLpos, hper⟩
  have hLproj : IsEventualPeriod (rowProj n 2) L := by
    refine ⟨Q, hLpos, fun t ht => ?_⟩
    unfold rowProj
    rw [hper t ht]
  have hm2L : m ^ 2 ∣ L := rowProj_two_period_dvd n (by omega) L hLproj
  have hm2Q : m ^ 2 ∣ Q := Nat.dvd_trans hm2L hLQ
  let shift := (h + 1) * d3
  let Q' := Q + shift * L
  have hval' : selfBanningRow n (Q' + 2) = n + 2 := by
    have heq : Q' + 2 = (Q + 2) + shift * L := by
      dsimp only [Q']
      omega
    rw [heq, eventual_add_mul hper shift (Q + 2) (by omega), hval]
  have hm2Q' : m ^ 2 ∣ Q' := Nat.dvd_add hm2Q (Nat.dvd_trans hm2L (Nat.dvd_mul_left L shift))
  have hQ'ge : (h + 1) * d3 ≤ Q' := by
    have h1 : shift ≤ shift * L := Nat.le_mul_of_pos_right shift hLpos
    dsimp only [Q', shift] at *
    omega
  rcases hm2Q' with ⟨K, hKQ'⟩
  have hQ'eq : Q' = m * (m * K) := by
    rw [hKQ', Nat.pow_two, Nat.mul_assoc]
  have hKpos : 1 ≤ K := by
    cases K with
    | zero =>
      simp at hQ'eq
      have : 0 < (h + 1) * d3 := Nat.mul_pos (by omega) (by omega)
      omega
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hmKpos : h + 1 ≤ m * K := by
    have h1 : m ≤ m * K := Nat.le_mul_of_pos_right m hKpos
    omega
  -- Base step (j = 1): selfBanningRow n (Q' - d3) = n + 2
  have hbase : selfBanningRow n (Q' - d3) = n + 2 := by
    have hq1_ne0 : selfBanningRow n (Q' - 1) ≠ n := by
      intro heq
      have hmod0 : (Q' - 1) % m = 0 := (first_symbol_iff_local n (Q' - 1)).1 heq
      have hmod : (Q' - 1) % m = m - 1 :=
        mod_eq_of_eq_mul_add (by omega) (show Q' - 1 = m * (m * K - 1) + (m - 1) by
          have hstep : m * (m * K) = m * (m * K - 1) + m := by
            have hsub : m * K = (m * K - 1) + 1 := by omega
            conv => lhs; rw [hsub, Nat.mul_succ]
          omega)
      omega
    have hq1_ne1 : selfBanningRow n (Q' - 1) ≠ n + 1 := by
      intro heq
      rcases (second_symbol_iff n (by omega) (Q' - 1)).1 heq with ⟨hqlt, _⟩
      have hdecomp : Q' - 1 = m * (m * K - 1) + (m - 1) := by
        have hstep : m * (m * K) = m * (m * K - 1) + m := by
          have hsub : m * K = (m * K - 1) + 1 := by omega
          conv => lhs; rw [hsub, Nat.mul_succ]
        omega
      have hdiv : (Q' - 1) / m = m * K - 1 := div_eq_of_eq_mul_add (by omega : m - 1 < m) hdecomp
      have hmod : (m * K - 1) % m = m - 1 :=
        mod_eq_of_eq_mul_add (by omega : m - 1 < m) (show m * K - 1 = m * (K - 1) + (m - 1) by
          have hstep : m * K = m * (K - 1) + m := by
            have hsub : K = (K - 1) + 1 := by omega
            conv => lhs; rw [hsub, Nat.mul_succ]
          omega)
      change ((Q' - 1) / m) % m < n at hqlt
      rw [hdiv, hmod] at hqlt
      omega
    have hq1_ne2 : selfBanningRow n (Q' - 1) ≠ n + 2 := by
      intro heq
      have hnb : ¬ IsBanned (selfBanningRow n) (Q' + 2) (n + 2) := by
        rw [← hval']
        exact (selfBanningRow_spec n (Q' + 2)).2.1
      exact hnb ⟨Q' - 1, by omega, by omega, heq⟩
    have hq1_gt : n + 2 < selfBanningRow n (Q' - 1) := by
      have hge := (selfBanningRow_spec n (Q' - 1)).1
      omega
    have hban : IsBanned (selfBanningRow n) (Q' - 1) (n + 2) :=
      (selfBanningRow_spec n (Q' - 1)).2.2 (n + 2) (by omega) hq1_gt
    rcases hban with ⟨s, hslt, hdist, hsval⟩
    have hnb : ¬ IsBanned (selfBanningRow n) (Q' + 2) (n + 2) := by
      rw [← hval']
      exact (selfBanningRow_spec n (Q' + 2)).2.1
    have hsle : s + (n + 2) < Q' + 2 :=
      Nat.lt_of_not_ge fun hle => hnb ⟨s, by omega, hle, hsval⟩
    have hne_m : s ≠ Q' - m := by
      intro heq
      subst heq
      have hmod : (Q' - m) % m = 0 :=
        mod_eq_of_eq_mul_add (by omega : 0 < m) (show Q' - m = m * (m * K - 1) + 0 by
          have hstep : m * (m * K) = m * (m * K - 1) + m := by
            have hsub : m * K = (m * K - 1) + 1 := by omega
            conv => lhs; rw [hsub, Nat.mul_succ]
          omega)
      have ha : selfBanningRow n (Q' - m) = n := (first_symbol_iff_local n _).2 hmod
      omega
    have hne_m1 : s ≠ Q' - m - 1 := by
      intro heq
      subst heq
      have hdecomp : Q' - m - 1 = m * (m * K - 2) + (m - 1) := by
        have hstep : m * (m * K) = m * (m * K - 2) + m + m := by
          have hsub : m * K = (m * K - 2) + 2 := by omega
          conv => lhs; rw [hsub, Nat.mul_add, Nat.mul_two, ← Nat.add_assoc]
        omega
      have hdiv : (Q' - m - 1) / m = m * K - 2 :=
        div_eq_of_eq_mul_add (by omega : m - 1 < m) hdecomp
      have hmod : (Q' - m - 1) % m = m - 1 :=
        mod_eq_of_eq_mul_add (by omega : m - 1 < m) hdecomp
      have hqmod : (m * K - 2) % m = m - 2 :=
        mod_eq_of_eq_mul_add (by omega : m - 2 < m) (show m * K - 2 = m * (K - 1) + (m - 2) by
          have hstep : m * K = m * (K - 1) + m := by
            have hsub : K = (K - 1) + 1 := by omega
            conv => lhs; rw [hsub, Nat.mul_succ]
          omega)
      have hsec : isSecondPos n (Q' - m - 1) := by
        change ((Q' - m - 1) / m) % m < n ∧ (Q' - m - 1) % m = 1 + ((Q' - m - 1) / m) % m
        rw [hdiv, hmod, hqmod]
        omega
      have ha : selfBanningRow n (Q' - m - 1) = n + 1 := (second_symbol_iff n (by omega) _).2 hsec
      omega
    have hseq : s = Q' - d3 := by omega
    rwa [← hseq]
  -- Inductive step: for every 1 ≤ j ≤ h, selfBanningRow n (Q' - j * d3) = n + 2
  have hchain : ∀ j : Nat, 1 ≤ j → j ≤ h → selfBanningRow n (Q' - j * d3) = n + 2 := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hjh
      by_cases hj0 : j = 0
      · subst hj0
        simpa [Nat.one_mul] using hbase
      · have hjge : 1 ≤ j := by omega
        have hjlt : j < h := by omega
        have hprev : selfBanningRow n (Q' - j * d3) = n + 2 := ih hjge (by omega)
        let u := Q' - j * d3
        have hjd3le : (j + 1) * d3 ≤ Q' := by
          have h1 : (j + 1) * d3 ≤ (h + 1) * d3 := Nat.mul_le_mul_right d3 (by omega)
          omega
        have hjd3 : j * d3 = m * j + 2 * j := by
          dsimp only [d3]
          rw [Nat.mul_add, Nat.mul_comm j m, Nat.mul_comm j 2]
        have hu1ge : 1 ≤ u := by
          have hlt1 : j * d3 < (j + 1) * d3 := by
            rw [Nat.succ_mul]
            omega
          dsimp only [u]
          omega
        have hudecomp : u - 1 = m * (m * K - (j + 1)) + (m - (2 * j + 1)) := by
          have h1 : m * (m * K) = m * (m * K - (j + 1)) + m * (j + 1) := by
            have hsub : m * K = (m * K - (j + 1)) + (j + 1) := by omega
            conv => lhs; rw [hsub, Nat.mul_add]
          have h2 : m * (j + 1) = m * j + m := Nat.mul_succ m j
          dsimp only [u]
          omega
        have hudiv : (u - 1) / m = m * K - (j + 1) :=
          div_eq_of_eq_mul_add (by omega : m - (2 * j + 1) < m) hudecomp
        have humod : (u - 1) % m = m - (2 * j + 1) :=
          mod_eq_of_eq_mul_add (by omega : m - (2 * j + 1) < m) hudecomp
        have hu_ne0 : selfBanningRow n (u - 1) ≠ n := by
          intro heq
          have hmod0 := (first_symbol_iff_local n (u - 1)).1 heq
          change (u - 1) % m = 0 at hmod0
          omega
        have hu_ne1 : selfBanningRow n (u - 1) ≠ n + 1 := by
          intro heq
          rcases (second_symbol_iff n (by omega) (u - 1)).1 heq with ⟨_, hreq⟩
          have hqmod : (m * K - (j + 1)) % m = m - (j + 1) :=
            mod_eq_of_eq_mul_add (by omega : m - (j + 1) < m)
              (show m * K - (j + 1) = m * (K - 1) + (m - (j + 1)) by
                have hstep : m * K = m * (K - 1) + m := by
                  have hsub : K = (K - 1) + 1 := by omega
                  conv => lhs; rw [hsub, Nat.mul_succ]
                omega)
          change (u - 1) % m = 1 + ((u - 1) / m) % m at hreq
          rw [hudiv, humod, hqmod] at hreq
          omega
        have hu_ne2 : selfBanningRow n (u - 1) ≠ n + 2 := by
          intro heq
          have hnb : ¬ IsBanned (selfBanningRow n) u (n + 2) := by
            rw [← hprev]
            exact (selfBanningRow_spec n u).2.1
          exact hnb ⟨u - 1, by omega, by omega, heq⟩
        have hu_gt : n + 2 < selfBanningRow n (u - 1) := by
          have hge := (selfBanningRow_spec n (u - 1)).1
          omega
        have hstep := (unique_pred_of_open_left (n := n) (u := u) (v := n + 2)
          (by omega) hprev hu_gt hu1ge).2
        have hsub : u - (n + 2 + 1) = Q' - (j + 1) * d3 := by
          dsimp only [u, d3, m]
          rw [Nat.succ_mul]
          omega
        rwa [hsub] at hstep
  -- Collision at j = h: Q' - h * d3 is a multiple of m
  have hfinal : selfBanningRow n (Q' - h * d3) = n + 2 := hchain h (by omega) (Nat.le_refl h)
  have hhd3 : h * d3 = m * (h + 1) := by
    dsimp only [d3]
    rw [Nat.mul_add, Nat.mul_comm h m, Nat.mul_comm h 2, Nat.mul_succ]
    omega
  have hmod0 : (Q' - h * d3) % m = 0 :=
    mod_eq_of_eq_mul_add (by omega : 0 < m)
      (show Q' - h * d3 = m * (m * K - (h + 1)) + 0 by
        have h1 : m * (m * K) = m * (m * K - (h + 1)) + m * (h + 1) := by
          have hsub : m * K = (m * K - (h + 1)) + (h + 1) := by omega
          conv => lhs; rw [hsub, Nat.mul_add]
        omega)
  have ha_eq_n : selfBanningRow n (Q' - h * d3) = n := (first_symbol_iff_local n _).2 hmod0
  omega

/-! ### Part 4: Even `n ≥ 4`, `3 ∤ n` Backward Chain Exclusion (Proposition 3.4) -/

private theorem even_not_div3_no_fourth_at_aligned_aux (h : Nat) (hh : 2 ≤ h)
    (hndiv3 : (2 * h) % 3 ≠ 0) (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow (2 * h)) Q) :
    selfBanningRow (2 * h) (Q + 3) ≠ 2 * h + 3 := by
  intro hval
  let n := 2 * h
  let m := 2 * h + 1
  let h1 := h + 1
  let R := m * h1
  let P3 := m ^ 2 * h1
  let D := m + 3
  rcases hQ with ⟨L, _, hLQ, hLpos, hper⟩
  have hLproj : IsEventualPeriod (rowProj (2 * h) 3) L := by
    refine ⟨Q, hLpos, fun t ht => ?_⟩
    unfold rowProj
    rw [hper t ht]
  have hP3L : P3 ∣ L := rowProj_three_period_dvd h (by omega) L hLproj
  have hP3Q : P3 ∣ Q := Nat.dvd_trans hP3L hLQ
  let shift := (h + 2) * D + P3
  let Q' := Q + shift * L
  have hval' : selfBanningRow n (Q' + 3) = n + 3 := by
    have heq : Q' + 3 = (Q + 3) + shift * L := by
      dsimp only [Q']
      omega
    rw [heq, eventual_add_mul hper shift (Q + 3) (by omega), hval]
  have hP3Q' : P3 ∣ Q' := Nat.dvd_add hP3Q (Nat.dvd_trans hP3L (Nat.dvd_mul_left L shift))
  have hQ'ge : (h + 2) * D + P3 ≤ Q' := by
    have hle : shift ≤ shift * L := Nat.le_mul_of_pos_right shift hLpos
    dsimp only [Q', shift] at *
    omega
  rcases hP3Q' with ⟨K, hKQ'⟩
  have hP3eq : P3 = m * R := by
    dsimp only [P3, R]
    rw [Nat.pow_two, Nat.mul_assoc]
  have hQ'eq : Q' = m * (R * K) := by
    rw [hKQ', hP3eq, Nat.mul_assoc]
  have hRKeq : R * K = m * (h1 * K) := by
    dsimp only [R]
    rw [Nat.mul_assoc]
  have hKpos : 1 ≤ K := by
    cases K with
    | zero =>
      simp at hQ'eq
      have : 0 < P3 := by
        rw [hP3eq]
        exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
      omega
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hRge_h1 : h1 ≤ R := Nat.le_mul_of_pos_left h1 (by omega : 0 < m)
  have hRKge : h + 3 ≤ R * K := by
    have hmleR : m ≤ R := Nat.le_mul_of_pos_right m (by omega : 0 < h1)
    have hRleRK : R ≤ R * K := Nat.le_mul_of_pos_right R hKpos
    omega
  -- Helper: backward symbol-3 positions Q' - j * (m + 2) for 1 ≤ j ≤ h
  have hthird_back : ∀ j : Nat, 1 ≤ j → j ≤ h →
      selfBanningRow n (Q' - j * (m + 2)) = n + 2 := by
    intro j hj1 hjh
    have hjm2 : j * (m + 2) = m * j + 2 * j := by
      rw [Nat.mul_add, Nat.mul_comm j m, Nat.mul_comm j 2]
    have hdecomp : Q' - j * (m + 2) = m * (R * K - (j + 1)) + (m - 2 * j) := by
      have hstep : m * (R * K) = m * (R * K - (j + 1)) + m * (j + 1) := by
        have hsub : R * K = (R * K - (j + 1)) + (j + 1) := by omega
        conv => lhs; rw [hsub, Nat.mul_add]
      have hsucc : m * (j + 1) = m * j + m := Nat.mul_succ m j
      omega
    have hdiv : (Q' - j * (m + 2)) / m = R * K - (j + 1) :=
      div_eq_of_eq_mul_add (by omega : m - 2 * j < m) hdecomp
    have hmod : (Q' - j * (m + 2)) % m = m - 2 * j :=
      mod_eq_of_eq_mul_add (by omega : m - 2 * j < m) hdecomp
    have hRmod : (R * K - (j + 1)) % R = R - (j + 1) := by
      have hRKstep : R * K = R * (K - 1) + R := by
        have hsub : K = (K - 1) + 1 := by omega
        conv => lhs; rw [hsub, Nat.mul_succ]
      have hRlt : R - (j + 1) < R := by omega
      exact mod_eq_of_eq_mul_add hRlt
        (show R * K - (j + 1) = R * (K - 1) + (R - (j + 1)) by omega)
    have hRdecomp : R - (j + 1) = h1 * (m - 1) + (h - j) := by
      have hRstep : R = h1 * (m - 1) + h1 := by
        dsimp only [R]
        rw [Nat.mul_comm]
        have hsub : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hsub, Nat.mul_succ]
      omega
    have hb : (R - (j + 1)) / h1 = m - 1 :=
      div_eq_of_eq_mul_add (by omega : h - j < h1) hRdecomp
    have hj' : (R - (j + 1)) % h1 = h - j :=
      mod_eq_of_eq_mul_add (by omega : h - j < h1) hRdecomp
    have his3 : isThirdPos h (Q' - j * (m + 2)) := by
      change (((Q' - j * (m + 2)) / m) % R) % h1 < h ∧
        (Q' - j * (m + 2)) % m = 1 + 2 * ((((Q' - j * (m + 2)) / m) % R) % h1) +
          (if (((Q' - j * (m + 2)) / m) % R) / h1 % 2 = 0 ∧
              (((Q' - j * (m + 2)) / m) % R) / h1 ≤ 2 * ((((Q' - j * (m + 2)) / m) % R) % h1)
           then 1 else 0)
      rw [hdiv, hmod, hRmod, hb, hj']
      have hnotle : ¬ (m - 1 ≤ 2 * (h - j)) := by omega
      simp only [hnotle, and_false, ↓reduceIte]
      omega
    exact (third_symbol_iff h (by omega) _).2 his3
  -- Base step (j = 1): selfBanningRow n (Q' - D) = n + 3
  have hbase : selfBanningRow n (Q' - D) = n + 3 := by
    have hdecomp1 : Q' - 1 = m * (R * K - 1) + (m - 1) := by
      have hstep : m * (R * K) = m * (R * K - 1) + m := by
        have hsub : R * K = (R * K - 1) + 1 := by omega
        conv => lhs; rw [hsub, Nat.mul_succ]
      omega
    have hdiv1 : (Q' - 1) / m = R * K - 1 :=
      div_eq_of_eq_mul_add (by omega : m - 1 < m) hdecomp1
    have hmod1 : (Q' - 1) % m = m - 1 :=
      mod_eq_of_eq_mul_add (by omega : m - 1 < m) hdecomp1
    have hq1_ne0 : selfBanningRow n (Q' - 1) ≠ n := by
      intro heq
      have hmod0 : (Q' - 1) % m = 0 := (first_symbol_iff_local n (Q' - 1)).1 heq
      omega
    have hq1_ne1 : selfBanningRow n (Q' - 1) ≠ n + 1 := by
      intro heq
      rcases (second_symbol_iff n (by omega) (Q' - 1)).1 heq with ⟨hqlt, _⟩
      have hqmod : (R * K - 1) % m = m - 1 :=
        mod_eq_of_eq_mul_add (by omega : m - 1 < m)
          (show R * K - 1 = m * (h1 * K - 1) + (m - 1) by
            have hpos : 1 ≤ h1 * K := Nat.mul_pos (by omega) hKpos
            have hstep : m * (h1 * K) = m * (h1 * K - 1) + m := by
              have hsub : h1 * K = (h1 * K - 1) + 1 := by omega
              conv => lhs; rw [hsub, Nat.mul_succ]
            omega)
      change ((Q' - 1) / m) % m < n at hqlt
      rw [hdiv1, hqmod] at hqlt
      omega
    have hq1_ne2 : selfBanningRow n (Q' - 1) ≠ n + 2 := by
      intro heq
      rcases (third_symbol_iff h (by omega) (Q' - 1)).1 heq with ⟨hjlt, _⟩
      have hRmod : (R * K - 1) % R = R - 1 := by
        have hRKstep : R * K = R * (K - 1) + R := by
          have hsub : K = (K - 1) + 1 := by omega
          conv => lhs; rw [hsub, Nat.mul_succ]
        exact mod_eq_of_eq_mul_add (by omega) (show R * K - 1 = R * (K - 1) + (R - 1) by omega)
      have hRdec : R - 1 = h1 * (m - 1) + h := by
        have hRstep : R = h1 * (m - 1) + h1 := by
          dsimp only [R]
          rw [Nat.mul_comm]
          have hsub : m = (m - 1) + 1 := by omega
          conv => lhs; rw [hsub, Nat.mul_succ]
        omega
      have hjh : (R - 1) % h1 = h := mod_eq_of_eq_mul_add (by omega : h < h1) hRdec
      change (((Q' - 1) / m) % R) % h1 < h at hjlt
      rw [hdiv1, hRmod, hjh] at hjlt
      omega
    have hq1_ne3 : selfBanningRow n (Q' - 1) ≠ n + 3 := by
      intro heq
      have hnb : ¬ IsBanned (selfBanningRow n) (Q' + 3) (n + 3) := by
        rw [← hval']
        exact (selfBanningRow_spec n (Q' + 3)).2.1
      exact hnb ⟨Q' - 1, by omega, by omega, heq⟩
    have hq1_gt : n + 3 < selfBanningRow n (Q' - 1) := by
      have hge := (selfBanningRow_spec n (Q' - 1)).1
      omega
    have hban : IsBanned (selfBanningRow n) (Q' - 1) (n + 3) :=
      (selfBanningRow_spec n (Q' - 1)).2.2 (n + 3) (by omega) hq1_gt
    rcases hban with ⟨s, hslt, hdist, hsval⟩
    have hnb : ¬ IsBanned (selfBanningRow n) (Q' + 3) (n + 3) := by
      rw [← hval']
      exact (selfBanningRow_spec n (Q' + 3)).2.1
    have hsle : s + (n + 3) < Q' + 3 :=
      Nat.lt_of_not_ge fun hle => hnb ⟨s, by omega, hle, hsval⟩
    have hne_m : s ≠ Q' - m := by
      intro heq
      subst heq
      have hmod : (Q' - m) % m = 0 :=
        mod_eq_of_eq_mul_add (by omega : 0 < m) (show Q' - m = m * (R * K - 1) + 0 by
          have hstep : m * (R * K) = m * (R * K - 1) + m := by
            have hsub : R * K = (R * K - 1) + 1 := by omega
            conv => lhs; rw [hsub, Nat.mul_succ]
          omega)
      have ha : selfBanningRow n (Q' - m) = n := (first_symbol_iff_local n _).2 hmod
      omega
    have hne_m1 : s ≠ Q' - m - 1 := by
      intro heq
      subst heq
      have hdec : Q' - m - 1 = m * (R * K - 2) + (m - 1) := by
        have hstep : m * (R * K) = m * (R * K - 2) + m + m := by
          have hsub : R * K = (R * K - 2) + 2 := by omega
          conv => lhs; rw [hsub, Nat.mul_add, Nat.mul_two, ← Nat.add_assoc]
        omega
      have hdiv : (Q' - m - 1) / m = R * K - 2 :=
        div_eq_of_eq_mul_add (by omega : m - 1 < m) hdec
      have hmod : (Q' - m - 1) % m = m - 1 :=
        mod_eq_of_eq_mul_add (by omega : m - 1 < m) hdec
      have hqmod : (R * K - 2) % m = m - 2 :=
        mod_eq_of_eq_mul_add (by omega : m - 2 < m)
          (show R * K - 2 = m * (h1 * K - 1) + (m - 2) by
            have hpos : 1 ≤ h1 * K := Nat.mul_pos (by omega) hKpos
            have hstep : m * (h1 * K) = m * (h1 * K - 1) + m := by
              have hsub : h1 * K = (h1 * K - 1) + 1 := by omega
              conv => lhs; rw [hsub, Nat.mul_succ]
            omega)
      have hsec : isSecondPos n (Q' - m - 1) := by
        change ((Q' - m - 1) / m) % m < n ∧ (Q' - m - 1) % m = 1 + ((Q' - m - 1) / m) % m
        rw [hdiv, hmod, hqmod]
        omega
      have ha : selfBanningRow n (Q' - m - 1) = n + 1 := (second_symbol_iff n (by omega) _).2 hsec
      omega
    have hne_m2 : s ≠ Q' - m - 2 := by
      intro heq
      subst heq
      have ha := hthird_back 1 (Nat.le_refl 1) (by omega)
      have heq2 : Q' - 1 * (m + 2) = Q' - m - 2 := by omega
      rw [heq2] at ha
      omega
    have hseq : s = Q' - D := by omega
    rwa [← hseq]
  -- Inductive step: for every 1 ≤ j ≤ h + 1, selfBanningRow n (Q' - j * D) = n + 3
  have hchain : ∀ j : Nat, 1 ≤ j → j ≤ h + 1 → selfBanningRow n (Q' - j * D) = n + 3 := by
    intro j
    induction j with
    | zero => intro hj0; omega
    | succ j ih =>
      intro _ hjh1
      by_cases hj0 : j = 0
      · subst hj0
        simpa [Nat.one_mul] using hbase
      · have hj1 : 1 ≤ j := by omega
        have hjh : j ≤ h := by omega
        have hprev : selfBanningRow n (Q' - j * D) = n + 3 := ih hj1 (by omega)
        let u := Q' - j * D
        have hjDle : (j + 1) * D ≤ Q' := by
          have hle : (j + 1) * D ≤ (h + 2) * D := Nat.mul_le_mul_right D (by omega)
          omega
        have hu1ge : 1 ≤ u := by
          have hlt1 : j * D < (j + 1) * D := by
            rw [Nat.succ_mul]
            omega
          dsimp only [u]
          omega
        have hjD : j * D = m * j + 3 * j := by
          dsimp only [D]
          rw [Nat.mul_add, Nat.mul_comm j m, Nat.mul_comm j 3]
        have hne_m : 3 * j + 1 ≠ m := by omega
        have hu_ne01 : selfBanningRow n (u - 1) ≠ n ∧ selfBanningRow n (u - 1) ≠ n + 1 := by
          by_cases hlt : 3 * j + 1 < m
          · have hdec : u - 1 = m * (R * K - (j + 1)) + (m - (3 * j + 1)) := by
              have hstep : m * (R * K) = m * (R * K - (j + 1)) + m * (j + 1) := by
                have hsub : R * K = (R * K - (j + 1)) + (j + 1) := by omega
                conv => lhs; rw [hsub, Nat.mul_add]
              have hsucc : m * (j + 1) = m * j + m := Nat.mul_succ m j
              dsimp only [u]
              omega
            have hdiv : (u - 1) / m = R * K - (j + 1) :=
              div_eq_of_eq_mul_add (by omega : m - (3 * j + 1) < m) hdec
            have hmod : (u - 1) % m = m - (3 * j + 1) :=
              mod_eq_of_eq_mul_add (by omega : m - (3 * j + 1) < m) hdec
            refine ⟨fun heq => by
              have hmod0 : (u - 1) % m = 0 := (first_symbol_iff_local n (u - 1)).1 heq
              omega, ?_⟩
            intro heq
            rcases (second_symbol_iff n (by omega) (u - 1)).1 heq with ⟨_, hreq⟩
            have hqmod : (R * K - (j + 1)) % m = m - (j + 1) :=
              mod_eq_of_eq_mul_add (by omega : m - (j + 1) < m)
                (show R * K - (j + 1) = m * (h1 * K - 1) + (m - (j + 1)) by
                  have hpos : 1 ≤ h1 * K := Nat.mul_pos (by omega) hKpos
                  have hstep : m * (h1 * K) = m * (h1 * K - 1) + m := by
                    have hsub : h1 * K = (h1 * K - 1) + 1 := by omega
                    conv => lhs; rw [hsub, Nat.mul_succ]
                  omega)
            change (u - 1) % m = 1 + ((u - 1) / m) % m at hreq
            rw [hdiv, hmod, hqmod] at hreq
            omega
          · have hgt : m < 3 * j + 1 := by omega
            have hdec : u - 1 = m * (R * K - (j + 2)) + (2 * m - (3 * j + 1)) := by
              have hstep : m * (R * K) = m * (R * K - (j + 2)) + m * (j + 2) := by
                have hsub : R * K = (R * K - (j + 2)) + (j + 2) := by omega
                conv => lhs; rw [hsub, Nat.mul_add]
              have hsucc : m * (j + 2) = m * j + 2 * m := by
                rw [Nat.mul_add, Nat.mul_comm m 2]
              dsimp only [u]
              omega
            have hdiv : (u - 1) / m = R * K - (j + 2) :=
              div_eq_of_eq_mul_add (by omega : 2 * m - (3 * j + 1) < m) hdec
            have hmod : (u - 1) % m = 2 * m - (3 * j + 1) :=
              mod_eq_of_eq_mul_add (by omega : 2 * m - (3 * j + 1) < m) hdec
            refine ⟨fun heq => by
              have hmod0 : (u - 1) % m = 0 := (first_symbol_iff_local n (u - 1)).1 heq
              omega, ?_⟩
            intro heq
            rcases (second_symbol_iff n (by omega) (u - 1)).1 heq with ⟨_, hreq⟩
            have hqmod : (R * K - (j + 2)) % m = m - (j + 2) :=
              mod_eq_of_eq_mul_add (by omega : m - (j + 2) < m)
                (show R * K - (j + 2) = m * (h1 * K - 1) + (m - (j + 2)) by
                  have hpos : 1 ≤ h1 * K := Nat.mul_pos (by omega) hKpos
                  have hstep : m * (h1 * K) = m * (h1 * K - 1) + m := by
                    have hsub : h1 * K = (h1 * K - 1) + 1 := by omega
                    conv => lhs; rw [hsub, Nat.mul_succ]
                  omega)
            change (u - 1) % m = 1 + ((u - 1) / m) % m at hreq
            rw [hdiv, hmod, hqmod] at hreq
            omega
        have hu_ne2 : selfBanningRow n (u - 1) ≠ n + 2 := by
          intro heq
          let t3 := Q' - j * (m + 2)
          have ht3 : selfBanningRow n t3 = n + 2 := hthird_back j hj1 hjh
          have hnb : ¬ IsBanned (selfBanningRow n) t3 (n + 2) := by
            rw [← ht3]
            exact (selfBanningRow_spec n t3).2.1
          have hjm2 : j * (m + 2) = m * j + 2 * j := by
            rw [Nat.mul_add, Nat.mul_comm j m, Nat.mul_comm j 2]
          exact hnb ⟨u - 1, by dsimp only [u, t3]; omega, by dsimp only [u, t3]; omega, heq⟩
        have hu_ne3 : selfBanningRow n (u - 1) ≠ n + 3 := by
          intro heq
          have hnb : ¬ IsBanned (selfBanningRow n) u (n + 3) := by
            rw [← hprev]
            exact (selfBanningRow_spec n u).2.1
          exact hnb ⟨u - 1, by omega, by omega, heq⟩
        have hu_gt : n + 3 < selfBanningRow n (u - 1) := by
          have hge := (selfBanningRow_spec n (u - 1)).1
          omega
        have hstep := (unique_pred_of_open_left (n := n) (u := u) (v := n + 3)
          (by omega) hprev hu_gt hu1ge).2
        have hsub : u - (n + 3 + 1) = Q' - (j + 1) * D := by
          have hsucc : (j + 1) * D = j * D + D := Nat.succ_mul j D
          have hDeq : n + 3 + 1 = D := by omega
          dsimp only [u]
          rw [hDeq, hsucc, Nat.sub_sub]
        rwa [hsub] at hstep
  -- Terminal collision at j = h + 1: Q' - (h + 1) * D holds symbol n + 1
  have hfinal : selfBanningRow n (Q' - (h + 1) * D) = n + 3 :=
    hchain (h + 1) (by omega) (Nat.le_refl (h + 1))
  have hh1D : (h + 1) * D = m * (h + 2) + (h + 2) := by
    dsimp only [D]
    rw [Nat.mul_add, Nat.mul_comm (h + 1) m]
    have hsucc : m * (h + 2) = m * (h + 1) + m := by
      have heq2 : h + 2 = (h + 1) + 1 := by omega
      rw [heq2, Nat.mul_succ]
    omega
  have hdec : Q' - (h + 1) * D = m * (R * K - (h + 3)) + (h - 1) := by
    have hstep : m * (R * K) = m * (R * K - (h + 3)) + m * (h + 3) := by
      have hsub : R * K = (R * K - (h + 3)) + (h + 3) := by omega
      conv => lhs; rw [hsub, Nat.mul_add]
    have hsucc : m * (h + 3) = m * (h + 2) + m := by
      have heq3 : h + 3 = (h + 2) + 1 := by omega
      rw [heq3, Nat.mul_succ]
    omega
  have hdiv : (Q' - (h + 1) * D) / m = R * K - (h + 3) :=
    div_eq_of_eq_mul_add (by omega : h - 1 < m) hdec
  have hmod : (Q' - (h + 1) * D) % m = h - 1 :=
    mod_eq_of_eq_mul_add (by omega : h - 1 < m) hdec
  have hqmod : (R * K - (h + 3)) % m = h - 2 :=
    mod_eq_of_eq_mul_add (by omega : h - 2 < m)
      (show R * K - (h + 3) = m * (h1 * K - 1) + (h - 2) by
        have hpos : 1 ≤ h1 * K := Nat.mul_pos (by omega) hKpos
        have hstep : m * (h1 * K) = m * (h1 * K - 1) + m := by
          have hsub : h1 * K = (h1 * K - 1) + 1 := by omega
          conv => lhs; rw [hsub, Nat.mul_succ]
        omega)
  have hsec : isSecondPos n (Q' - (h + 1) * D) := by
    change ((Q' - (h + 1) * D) / m) % m < n ∧
      (Q' - (h + 1) * D) % m = 1 + ((Q' - (h + 1) * D) / m) % m
    rw [hdiv, hmod, hqmod]
    omega
  have ha_eq_n1 : selfBanningRow n (Q' - (h + 1) * D) = n + 1 :=
    (second_symbol_iff n (by omega) _).2 hsec
  omega

/-- For every even `n ≥ 4` with `3 ∤ n` and every aligned periodic multiple `Q`,
`a_n(Q + 3) ≠ n + 3`. -/
theorem even_not_div3_no_fourth_at_aligned (n : Nat) (hn : 4 ≤ n) (heven : n % 2 = 0)
    (hndiv3 : n % 3 ≠ 0) (Q : Nat) (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + 3) ≠ n + 3 := by
  have hn2h : n = 2 * (n / 2) := by omega
  rw [hn2h] at hndiv3 hQ ⊢
  exact even_not_div3_no_fourth_at_aligned_aux (n / 2) (by omega) hndiv3 Q hQ

end SelfBanningRowsOpeningRunDeparture
