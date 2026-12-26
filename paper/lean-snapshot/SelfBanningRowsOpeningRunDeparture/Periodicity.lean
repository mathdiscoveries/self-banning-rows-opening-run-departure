/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.Defs

/-!
# Foundational Periodicity, Alignment, and Backward Predecessor Theory (`Periodicity`)

Self-contained pure-kernel Lean 4 (`Init`-only, zero Mathlib) proofs of the foundational lemmas
in Section 2 of `theoretician/report.md` for row `n` of OEIS A398589 (`selfBanningRow n`):

1. `opening_run`: `selfBanningRow n s = n + s` for all `0 ≤ s ≤ n`.
2. `first_symbol_iff`: `selfBanningRow n t = n ↔ (n + 1) ∣ t` for all `n ≥ 1`, `t ≥ 0`.
3. `row_upper_bound`: `selfBanningRow n t ≤ (n + 1) ^ 2` for all `n ≥ 1`, `t ≥ 0`.
4. `eventually_periodic`: every row `n ≥ 1` has a least eventual period `L > 0`.
5. `exists_aligned_multiple`: every row `n ≥ 1` admits an aligned periodic multiple `Q`.
6. Pure-to-aligned period alignment (`aligned_of_pure_period`, `aligned_of_pure_period_poly`,
   `aligned_eq_of_pure_proj`, `rowProj_eq_iff`, `aligned_eq_of_pure_proj_lt`) and least-period
   divisibility (`leastEventualPeriod_dvd`, `alignedMultiple_eq`).
7. Galois adjunction (`IsOpen`, `IsBStep`, `IsFStep`, `bStepFuel`, `isBStep_bStepFuel`,
   `galois_fStep_bStep`) and backward predecessor exclusion (`no_recurrence_of_envelope_merge`,
   `no_recurrence_of_bchain_merge_upto`, `no_recurrence_of_bchain_merge`).
8. Pure periodicity boundary: `row_one_purely_periodic` (`L(1) = 4`) and
   `row_two_purely_periodic` (`L(2) = 36`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

/-! ### Basic Specification Convenience Lemmas -/

theorem selfBanningRow_ge (n t : Nat) : n ≤ selfBanningRow n t :=
  (selfBanningRow_spec n t).1

theorem selfBanningRow_not_banned (n t : Nat) :
    ¬ IsBanned (selfBanningRow n) t (selfBanningRow n t) :=
  (selfBanningRow_spec n t).2.1

theorem selfBanningRow_lt_banned (n t v : Nat) (hvn : n ≤ v) (hvt : v < selfBanningRow n t) :
    IsBanned (selfBanningRow n) t v :=
  (selfBanningRow_spec n t).2.2 v hvn hvt

theorem selfBanningRow_le_of_not_banned (n t v : Nat)
    (hvn : n ≤ v) (hnb : ¬ IsBanned (selfBanningRow n) t v) :
    selfBanningRow n t ≤ v := by
  by_cases hlt : v < selfBanningRow n t
  · exact False.elim (hnb (selfBanningRow_lt_banned n t v hvn hlt))
  · omega

theorem selfBanningRow_eq_iff (n t v : Nat) :
    selfBanningRow n t = v ↔
      n ≤ v ∧ ¬ IsBanned (selfBanningRow n) t v ∧
      ∀ w : Nat, n ≤ w → w < v → IsBanned (selfBanningRow n) t w := by
  constructor
  · rintro rfl
    exact selfBanningRow_spec n t
  · rintro ⟨hvn, hnb, hlt⟩
    have hle : selfBanningRow n t ≤ v := selfBanningRow_le_of_not_banned n t v hvn hnb
    have hge : v ≤ selfBanningRow n t := by
      by_cases h : selfBanningRow n t < v
      · exact False.elim (selfBanningRow_not_banned n t (hlt (selfBanningRow n t) (selfBanningRow_ge n t) h))
      · omega
    omega

theorem selfBanningRow_zero_row (t : Nat) : selfBanningRow 0 t = 0 := by
  have hnb : ¬ IsBanned (selfBanningRow 0) t 0 := by
    rintro ⟨s, hst, hdist, _⟩
    omega
  have hle : selfBanningRow 0 t ≤ 0 := selfBanningRow_le_of_not_banned 0 t 0 (Nat.le_refl 0) hnb
  omega

/-! ### 1. Opening Run (Lemma 2.1) -/

/-- For every `n` and `0 ≤ s ≤ n`, `selfBanningRow n s = n + s`. -/
theorem opening_run (n s : Nat) (hs : s ≤ n) : selfBanningRow n s = n + s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rw [selfBanningRow_eq_iff]
    refine ⟨by omega, ?_, ?_⟩
    · rintro ⟨r, hrs, _, hval⟩
      have hr : selfBanningRow n r = n + r := ih r hrs (by omega)
      omega
    · intro w hwn hws
      refine ⟨w - n, by omega, by omega, ?_⟩
      have hsub : w - n < s := by omega
      have hval : selfBanningRow n (w - n) = n + (w - n) := ih (w - n) hsub (by omega)
      omega

theorem selfBanningRow_zero (n : Nat) : selfBanningRow n 0 = n := by
  simpa using opening_run n 0 (Nat.zero_le n)

/-! ### 2. First Symbol Clock (Lemma 2.2) -/

/-- For every `n ≥ 1` and `t ≥ 0`, `selfBanningRow n t = n ↔ (n + 1) ∣ t`. -/
theorem first_symbol_iff (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    selfBanningRow n t = n ↔ (n + 1) ∣ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have hEqIff : selfBanningRow n t = n ↔ ¬ IsBanned (selfBanningRow n) t n := by
      constructor
      · intro h
        have hnb := selfBanningRow_not_banned n t
        rwa [h] at hnb
      · intro hnb
        have hle := selfBanningRow_le_of_not_banned n t n (Nat.le_refl n) hnb
        have hge := selfBanningRow_ge n t
        omega
    rw [hEqIff]
    constructor
    · intro hnb
      by_cases hmod : t % (n + 1) = 0
      · exact Nat.dvd_of_mod_eq_zero hmod
      · exfalso
        apply hnb
        let s := (t / (n + 1)) * (n + 1)
        have hdiv : (n + 1) ∣ s := ⟨t / (n + 1), by rw [Nat.mul_comm]⟩
        have hlt : s < t := by
          have := Nat.div_add_mod t (n + 1)
          have hrem_pos : 0 < t % (n + 1) := Nat.pos_of_ne_zero hmod
          have hcomm : (t / (n + 1)) * (n + 1) = (n + 1) * (t / (n + 1)) := Nat.mul_comm _ _
          omega
        have hdist : t ≤ s + n := by
          have := Nat.div_add_mod t (n + 1)
          have hrem_lt : t % (n + 1) < n + 1 := Nat.mod_lt t (by omega)
          have hcomm : (t / (n + 1)) * (n + 1) = (n + 1) * (t / (n + 1)) := Nat.mul_comm _ _
          omega
        exact ⟨s, hlt, hdist, (ih s hlt).2 hdiv⟩
    · intro hdvd hban
      rcases hdvd with ⟨q, hq⟩
      rcases hban with ⟨s, hst, hdist, hval⟩
      rcases (ih s hst).1 hval with ⟨p, hp⟩
      have hpq : p < q := by
        by_cases hle : q ≤ p
        · have : (n + 1) * q ≤ (n + 1) * p := Nat.mul_le_mul_left (n + 1) hle
          omega
        · omega
      have hmul : (n + 1) * (p + 1) ≤ (n + 1) * q := Nat.mul_le_mul_left (n + 1) hpq
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

/-! ### 3. Quadratic Upper Bound (Lemma 2.3, Part 1) -/

private theorem filter_length_add_one_le_of_exists_false {α : Type}
    (l : List α) (p : α → Bool) (x : α) (hx : x ∈ l) (hpx : p x = false) :
    (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le p as
      omega
    · have hih := ih hmem
      cases hpa : p a <;> simp [hpa] <;> omega

private theorem filter_nonmult_block (m start : Nat) (hm : 0 < m) :
    ((List.range m).filter (fun i => (start + i) % m != 0)).length ≤ m - 1 := by
  let i0 := (m - start % m) % m
  have hi0_lt : i0 < m := Nat.mod_lt _ hm
  have hi0_mem : i0 ∈ List.range m := List.mem_range.2 hi0_lt
  have hmod0 : (start + i0) % m = 0 := by
    have hsm : start % m < m := Nat.mod_lt start hm
    by_cases h0 : start % m = 0
    · have hi0_zero : i0 = 0 := by simp [i0, h0]
      rw [hi0_zero, Nat.add_zero]
      exact h0
    · have hlt : m - start % m < m := by omega
      have hi0_eq : i0 = m - start % m := Nat.mod_eq_of_lt hlt
      rw [hi0_eq]
      have hdecomp := Nat.div_add_mod start m
      have hsum : start + (m - start % m) = m * (start / m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hsum]
      exact Nat.mul_mod_right m (start / m + 1)
  have hfalse : ((start + i0) % m != 0) = false := by simp [hmod0]
  have hle := filter_length_add_one_le_of_exists_false (List.range m)
    (fun i => (start + i) % m != 0) i0 hi0_mem hfalse
  rw [List.length_range] at hle
  omega

private theorem range_add_eq (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun i => a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc]

private theorem filter_nonmult_mul (m start q : Nat) (hm : 0 < m) :
    ((List.range (q * m)).filter (fun i => (start + i) % m != 0)).length ≤ q * (m - 1) := by
  induction q generalizing start with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * m = q * m + m := Nat.succ_mul q m
    rw [hmul, range_add_eq, List.filter_append, List.length_append, List.filter_map, List.length_map]
    have h1 := ih start
    have h2 : ((List.range m).filter ((fun i => (start + i) % m != 0) ∘ (fun i => q * m + i))).length ≤ m - 1 := by
      have hfn : ((fun i => (start + i) % m != 0) ∘ (fun i => q * m + i)) =
          (fun i => (start + q * m + i) % m != 0) := by
        funext i
        simp [Nat.add_assoc]
      rw [hfn]
      exact filter_nonmult_block m (start + q * m) hm
    rw [Nat.succ_mul]
    omega

/-- Quadratic upper bound: for every `n ≥ 1` and `t ≥ 0`, `selfBanningRow n t ≤ (n + 1) ^ 2`. -/
theorem row_upper_bound (n : Nat) (hn : 1 ≤ n) (t : Nat) :
    selfBanningRow n t ≤ (n + 1) ^ 2 := by
  let m := n + 1
  let M := m * m
  have hm_pos : 0 < m := by omega
  have hM_eq : (n + 1) ^ 2 = M := by
    show (n + 1) ^ 2 = (n + 1) * (n + 1)
    rw [Nat.pow_two]
  rw [hM_eq]
  let start := t - M
  let len := min t M
  let idxs := (List.range len).filter (fun i => (start + i) % m != 0)
  let vals := idxs.map (fun i => selfBanningRow n (start + i))
  have hlen : vals.length ≤ n * m := by
    rw [List.length_map]
    by_cases htM : M ≤ t
    · have hlen_eq : len = M := Nat.min_eq_right htM
      have h1 := filter_nonmult_mul m start m hm_pos
      have hm1 : m - 1 = n := by omega
      have hcomm : m * n = n * m := Nat.mul_comm m n
      rw [hm1, hcomm] at h1
      simp only [idxs, hlen_eq]
      exact h1
    · have hstart0 : start = 0 := by omega
      have hlen_eq : len = t := Nat.min_eq_left (by omega)
      have hq_le : t / m ≤ n := by
        have hlt : t < m * m := by omega
        have hdecomp := Nat.div_add_mod t m
        by_cases hgt : m ≤ t / m
        · have : m * m ≤ m * (t / m) := Nat.mul_le_mul_left m hgt
          omega
        · omega
      have hr_lt : t % m < m := Nat.mod_lt t hm_pos
      have ht_eq : t = (t / m) * m + t % m := by
        have := Nat.div_add_mod t m
        rw [Nat.mul_comm] at this
        omega
      simp only [idxs, hlen_eq, hstart0]
      rw [ht_eq, range_add_eq, List.filter_append, List.length_append,
        List.filter_map, List.length_map]
      have h1 := filter_nonmult_mul m 0 (t / m) hm_pos
      have hm1 : m - 1 = n := by omega
      rw [hm1] at h1
      by_cases hr0 : t % m = 0
      · have h2 : ((List.range (t % m)).filter
            ((fun i => (0 + i) % m != 0) ∘ (fun i => t / m * m + i))).length = 0 := by
          simp [hr0]
        have hqm : (t / m) * n ≤ n * n := Nat.mul_le_mul_right n hq_le
        have hnn : n * n ≤ n * m := Nat.mul_le_mul_left n (by omega)
        omega
      · have h0_mem : 0 ∈ List.range (t % m) := List.mem_range.2 (Nat.pos_of_ne_zero hr0)
        have h0_false : (((fun i => (0 + i) % m != 0) ∘ (fun i => t / m * m + i)) 0) = false := by
          simp [Nat.mul_mod_left]
        have h2 := filter_length_add_one_le_of_exists_false (List.range (t % m))
          ((fun i => (0 + i) % m != 0) ∘ (fun i => t / m * m + i)) 0 h0_mem h0_false
        rw [List.length_range] at h2
        have hqm : (t / m) * n ≤ n * n := Nat.mul_le_mul_right n hq_le
        have hnm : n * m = n * n + n := by
          show n * (n + 1) = n * n + n
          rw [Nat.mul_add, Nat.mul_one]
        omega
  obtain ⟨w, hw1, hw2, hwn⟩ := exists_not_mem_range_aux (n * m) vals (n + 1) hlen
  have hw_le_M : w ≤ M := by
    have hsum : (n + 1) + n * m = M := by
      show m + n * m = m * m
      have : (1 + n) * m = 1 * m + n * m := Nat.add_mul 1 n m
      have h1n : 1 + n = m := by omega
      rw [h1n, Nat.one_mul] at this
      omega
    omega
  have hnb : ¬ IsBanned (selfBanningRow n) t w := by
    rintro ⟨s, hst, hdist, hval⟩
    have hne : selfBanningRow n s ≠ n := by omega
    have hndvd : ¬ (m ∣ s) := fun hd => hne ((first_symbol_iff n hn s).2 hd)
    have hmod_ne : s % m ≠ 0 := fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hs_ge : start ≤ s := by omega
    let i := s - start
    have hi_add : start + i = s := by omega
    have hi_lt : i < len := by
      by_cases htM : M ≤ t
      · have hlen_eq : len = M := Nat.min_eq_right htM
        omega
      · have hlen_eq : len = t := Nat.min_eq_left (by omega)
        omega
    have hi_mem : i ∈ idxs := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.2 hi_lt, ?_⟩
      rw [hi_add]
      simp [hmod_ne]
    have hw_mem : w ∈ vals := by
      rw [List.mem_map]
      exact ⟨i, hi_mem, by rw [hi_add, hval]⟩
    exact hwn hw_mem
  exact Nat.le_trans (selfBanningRow_le_of_not_banned n t w (by omega) hnb) hw_le_M

/-! ### 4. Unconditional Eventual Periodicity & Aligned Multiples (Lemma 2.3 Part 2) -/

/-- Well-ordering of `Nat` for any inhabited predicate. -/
theorem nat_exists_min {P : Nat → Prop} (h : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k : Nat, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      by_cases hkn : k < n
      · exact False.elim (hlt ⟨k, hkn, hk⟩)
      · omega

/-- Bounded maximum of an inhabited predicate below `bound`. -/
theorem nat_exists_max_lt {P : Nat → Prop} {bound : Nat}
    (h : ∃ w : Nat, w < bound ∧ P w) :
    ∃ m : Nat, m < bound ∧ P m ∧ ∀ w : Nat, m < w → w < bound → ¬ P w := by
  have hQ : ∃ k : Nat, k < bound ∧ P (bound - 1 - k) := by
    rcases h with ⟨w, hwb, hw⟩
    refine ⟨bound - 1 - w, by omega, ?_⟩
    have heq : bound - 1 - (bound - 1 - w) = w := by omega
    rwa [heq]
  obtain ⟨k, ⟨hkb, hkP⟩, hkmin⟩ := nat_exists_min hQ
  refine ⟨bound - 1 - k, by omega, hkP, ?_⟩
  intro w hmw hwb hwP
  have hk' : bound - 1 - w < bound ∧ P (bound - 1 - (bound - 1 - w)) := by
    refine ⟨by omega, ?_⟩
    have heq : bound - 1 - (bound - 1 - w) = w := by omega
    rwa [heq]
  have hle := hkmin (bound - 1 - w) hk'
  omega

/-- Base-`B` integer encoding of the length-`k` window `(a t, a (t + 1), ..., a (t + k - 1))`. -/
def windowCode (a : Nat → Nat) (B : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | t, k + 1 => a (t + k) + B * windowCode a B t k

private theorem windowCode_lt (a : Nat → Nat) (B t k : Nat)
    (hbound : ∀ i : Nat, i < k → a (t + i) < B) :
    windowCode a B t k < B ^ k := by
  induction k with
  | zero => simp [windowCode]
  | succ k ih =>
    simp only [windowCode]
    have hih : windowCode a B t k < B ^ k := ih (fun i hi => hbound i (by omega))
    have hlast : a (t + k) < B := hbound k (Nat.lt_succ_self k)
    have hmul : B * (windowCode a B t k + 1) ≤ B * B ^ k :=
      Nat.mul_le_mul_left B hih
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.pow_succ']
    omega

private theorem windowCode_inj (a : Nat → Nat) (B t₁ t₂ k : Nat)
    (h1 : ∀ i : Nat, i < k → a (t₁ + i) < B)
    (h2 : ∀ i : Nat, i < k → a (t₂ + i) < B)
    (heq : windowCode a B t₁ k = windowCode a B t₂ k) :
    ∀ i : Nat, i < k → a (t₁ + i) = a (t₂ + i) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [windowCode] at heq
    have ha1 : a (t₁ + k) < B := h1 k (Nat.lt_succ_self k)
    have ha2 : a (t₂ + k) < B := h2 k (Nat.lt_succ_self k)
    have hBpos : 0 < B := by omega
    have hmod : a (t₁ + k) = a (t₂ + k) := by
      have hm1 : (a (t₁ + k) + B * windowCode a B t₁ k) % B = a (t₁ + k) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
      have hm2 : (a (t₂ + k) + B * windowCode a B t₂ k) % B = a (t₂ + k) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2]
      rw [← hm1, ← hm2, heq]
    have hdiv : windowCode a B t₁ k = windowCode a B t₂ k := by
      have hmul : B * windowCode a B t₁ k = B * windowCode a B t₂ k := by omega
      exact Nat.eq_of_mul_eq_mul_left hBpos hmul
    have hprev := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) hdiv
    intro i hi
    by_cases hik : i < k
    · exact hprev i hik
    · have : i = k := by omega
      rwa [this]

/-- Elementary pigeonhole principle: any sequence bounded below `N` repeats. -/
theorem exists_eq_of_lt_bound (N : Nat) :
    ∀ (f : Nat → Nat), (∀ i : Nat, f i < N) → ∃ i j : Nat, i < j ∧ f i = f j := by
  induction N with
  | zero =>
    intro f hf
    exact absurd (hf 0) (Nat.not_lt_zero _)
  | succ N ih =>
    intro f hf
    by_cases h1 : ∃ i : Nat, f i = N
    · rcases h1 with ⟨i, hi⟩
      by_cases h2 : ∃ j : Nat, i < j ∧ f j = N
      · rcases h2 with ⟨j, hij, hj⟩
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      · have hg : ∀ k : Nat, f (i + 1 + k) < N := by
          intro k
          have hlt := hf (i + 1 + k)
          have hne : f (i + 1 + k) ≠ N := fun heq => h2 ⟨i + 1 + k, by omega, heq⟩
          omega
        obtain ⟨k₁, k₂, hk, heq⟩ := ih (fun k => f (i + 1 + k)) hg
        exact ⟨i + 1 + k₁, i + 1 + k₂, by omega, heq⟩
    · have hf' : ∀ i : Nat, f i < N := by
        intro i
        have hlt := hf i
        have hne : f i ≠ N := fun heq => h1 ⟨i, heq⟩
        omega
      exact ih f hf'

private theorem selfBanningRow_window_propagate (n M t₁ t₂ : Nat)
    (hbound : ∀ t : Nat, selfBanningRow n t ≤ M)
    (hwin : ∀ i : Nat, i < M → selfBanningRow n (t₁ + i) = selfBanningRow n (t₂ + i)) :
    ∀ k : Nat, selfBanningRow n (t₁ + k) = selfBanningRow n (t₂ + k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hkM : k < M
    · exact hwin k hkM
    · have hban_iff : ∀ v : Nat, v ≤ M →
          (IsBanned (selfBanningRow n) (t₁ + k) v ↔ IsBanned (selfBanningRow n) (t₂ + k) v) := by
        intro v hvM
        constructor
        · rintro ⟨s, hst, hdist, hval⟩
          have hs_ge : t₁ ≤ s := by omega
          let r := s - t₁
          have hr_lt : r < k := by omega
          have hrs : t₁ + r = s := by omega
          refine ⟨t₂ + r, by omega, by omega, ?_⟩
          rw [← ih r hr_lt, hrs, hval]
        · rintro ⟨s, hst, hdist, hval⟩
          have hs_ge : t₂ ≤ s := by omega
          let r := s - t₂
          have hr_lt : r < k := by omega
          have hrs : t₂ + r = s := by omega
          refine ⟨t₁ + r, by omega, by omega, ?_⟩
          rw [ih r hr_lt, hrs, hval]
      have hb1 := hbound (t₁ + k)
      have hb2 := hbound (t₂ + k)
      rcases Nat.lt_trichotomy (selfBanningRow n (t₁ + k)) (selfBanningRow n (t₂ + k)) with hlt | heq | hgt
      · exfalso
        have hbanned2 := selfBanningRow_lt_banned n (t₂ + k) (selfBanningRow n (t₁ + k))
          (selfBanningRow_ge n (t₁ + k)) hlt
        exact selfBanningRow_not_banned n (t₁ + k) ((hban_iff _ hb1).2 hbanned2)
      · exact heq
      · exfalso
        have hbanned1 := selfBanningRow_lt_banned n (t₁ + k) (selfBanningRow n (t₂ + k))
          (selfBanningRow_ge n (t₂ + k)) hgt
        exact selfBanningRow_not_banned n (t₂ + k) ((hban_iff _ hb2).1 hbanned1)

/-- Every row `n ≥ 1` is eventually periodic and possesses a least eventual period `L > 0`. -/
theorem eventually_periodic (n : Nat) (hn : 1 ≤ n) :
    ∃ L : Nat, IsLeastEventualPeriod (selfBanningRow n) L := by
  let M := (n + 1) ^ 2
  let B := M + 1
  have hbound : ∀ t : Nat, selfBanningRow n t ≤ M := row_upper_bound n hn
  have hltB : ∀ t : Nat, selfBanningRow n t < B := fun t => Nat.lt_succ_of_le (hbound t)
  have hcode_lt : ∀ t : Nat, windowCode (selfBanningRow n) B t M < B ^ M :=
    fun t => windowCode_lt (selfBanningRow n) B t M (fun i _ => hltB (t + i))
  obtain ⟨t₁, t₂, hlt, heq⟩ := exists_eq_of_lt_bound (B ^ M)
    (fun t => windowCode (selfBanningRow n) B t M) hcode_lt
  have hwin : ∀ i : Nat, i < M → selfBanningRow n (t₁ + i) = selfBanningRow n (t₂ + i) :=
    windowCode_inj (selfBanningRow n) B t₁ t₂ M
      (fun i _ => hltB (t₁ + i)) (fun i _ => hltB (t₂ + i)) heq
  have hprop := selfBanningRow_window_propagate n M t₁ t₂ hbound hwin
  have hex : ∃ L : Nat, IsEventualPeriod (selfBanningRow n) L := by
    refine ⟨t₂ - t₁, t₁, by omega, ?_⟩
    intro t ht
    have h1 : t₁ + (t - t₁) = t := by omega
    have h2 : t₂ + (t - t₁) = t + (t₂ - t₁) := by omega
    have hstep := hprop (t - t₁)
    rw [h1, h2] at hstep
    exact hstep.symm
  exact nat_exists_min hex

/-- Every row `n ≥ 1` admits an aligned periodic multiple `Q`. -/
theorem exists_aligned_multiple (n : Nat) (hn : 1 ≤ n) :
    ∃ Q : Nat, IsAlignedMultiple (selfBanningRow n) Q := by
  obtain ⟨L, hleast⟩ := eventually_periodic n hn
  rcases hleast.1 with ⟨T, hLpos, hper⟩
  refine ⟨L * T, L, hleast, ⟨T, rfl⟩, hLpos, ?_⟩
  intro t ht
  have hTle : T ≤ L * T := Nat.le_mul_of_pos_left T hLpos
  exact hper t (Nat.le_trans hTle ht)

/-! ### 5. Bézout Identity, Period Divisibility, and Alignment (Lemma 2.4(1)-(2)) -/

/-- Natural-number Bézout identity: for `a > 0`, `∃ x y, x * a = y * b + gcd a b`. -/
theorem bezout_nat (a b : Nat) (ha : 0 < a) :
    ∃ x y : Nat, x * a = y * b + Nat.gcd a b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      exact ⟨1, 0, by simp⟩
    | succ b' =>
      let b := b' + 1
      have hb : 0 < b := Nat.succ_pos b'
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      by_cases hr : a % b = 0
      · have hdiv : b ∣ a := Nat.dvd_of_mod_eq_zero hr
        rcases hdiv with ⟨q, hq⟩
        have hqpos : 0 < q := by
          cases q with
          | zero => simp at hq; omega
          | succ _ => exact Nat.succ_pos _
        refine ⟨1, q - 1, ?_⟩
        rw [hgcd, hr, Nat.gcd_zero_right]
        have hqb : (q - 1) * b + b = q * b := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.succ_mul]
        rw [hqb, Nat.one_mul, hq, Nat.mul_comm]
      · have hlt : a % b < b := Nat.mod_lt a hb
        obtain ⟨x₁, y₁, h₁⟩ := ih (a % b) hlt b hb
        let u := x₁ + y₁ * (a / b)
        let v := y₁
        let d := Nat.gcd a b
        have huv : u * b = v * a + d := by
          have hda : b * (a / b) + a % b = a := Nat.div_add_mod a b
          have hu_exp : u * b = x₁ * b + y₁ * (b * (a / b)) := by
            simp only [u, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b]
          rw [hu_exp, h₁, ← hgcd]
          have hdist : y₁ * (a % b) + d + y₁ * (b * (a / b)) =
              y₁ * (b * (a / b) + a % b) + d := by
            rw [Nat.mul_add]; omega
          rw [hdist, hda]
        let k := u + v + 1
        have hka : u ≤ k * a := by
          have : k ≤ k * a := Nat.le_mul_of_pos_right k ha
          omega
        have hkb : v ≤ k * b := by
          have : k ≤ k * b := Nat.le_mul_of_pos_right k hb
          omega
        refine ⟨k * b - v, k * a - u, ?_⟩
        have hL : (k * b - v) * a + v * a = k * b * a := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hkb]
        have hR : (k * a - u) * b + u * b = k * a * b := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hka]
        have hcomm : k * b * a = k * a * b := by
          rw [Nat.mul_assoc, Nat.mul_comm b a, ← Nat.mul_assoc]
        change (k * b - v) * a = (k * a - u) * b + d
        omega

theorem eventualPeriod_add_mul {α : Type} {f : Nat → α} {L T : Nat}
    (hper : ∀ t : Nat, T ≤ t → f (t + L) = f t) (t k : Nat) (ht : T ≤ t) :
    f (t + k * L) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : t + (k + 1) * L = (t + k * L) + L := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hmul, hper (t + k * L) (by omega), ih]

theorem purePeriod_add_mul {α : Type} {f : Nat → α} {P : Nat}
    (hpure : ∀ t : Nat, f (t + P) = f t) (t k : Nat) :
    f (t + k * P) = f t :=
  eventualPeriod_add_mul (fun s _ => hpure s) t k (Nat.zero_le t)

theorem gcd_eventualPeriod_from {α : Type} {f : Nat → α} {L₁ L₂ T₁ T₂ : Nat}
    (h₁ : 0 < L₁)
    (hp₁ : ∀ t : Nat, T₁ ≤ t → f (t + L₁) = f t)
    (hp₂ : ∀ t : Nat, T₂ ≤ t → f (t + L₂) = f t) :
    0 < Nat.gcd L₁ L₂ ∧ ∀ t : Nat, max T₁ T₂ ≤ t → f (t + Nat.gcd L₁ L₂) = f t := by
  have hd_pos : 0 < Nat.gcd L₁ L₂ := Nat.gcd_pos_of_pos_left L₂ h₁
  refine ⟨hd_pos, ?_⟩
  obtain ⟨x, y, hxy⟩ := bezout_nat L₁ L₂ h₁
  intro t ht
  have ht₁ : T₁ ≤ t := Nat.le_trans (Nat.le_max_left T₁ T₂) ht
  have ht₂ : T₂ ≤ t + Nat.gcd L₁ L₂ := by
    have := Nat.le_trans (Nat.le_max_right T₁ T₂) ht
    omega
  have hstep1 : f (t + Nat.gcd L₁ L₂) = f ((t + Nat.gcd L₁ L₂) + y * L₂) :=
    (eventualPeriod_add_mul hp₂ (t + Nat.gcd L₁ L₂) y ht₂).symm
  have hidx : (t + Nat.gcd L₁ L₂) + y * L₂ = t + x * L₁ := by omega
  have hstep2 : f (t + x * L₁) = f t := eventualPeriod_add_mul hp₁ t x ht₁
  rw [hstep1, hidx, hstep2]

theorem leastEventualPeriod_dvd {a : Nat → Nat} {L P : Nat}
    (hL : IsLeastEventualPeriod a L) (hP : IsEventualPeriod a P) : L ∣ P := by
  rcases hL.1 with ⟨T₁, hLpos, hp₁⟩
  rcases hP with ⟨T₂, _, hp₂⟩
  obtain ⟨hdpos, hpd⟩ := gcd_eventualPeriod_from hLpos hp₁ hp₂
  have hle : L ≤ Nat.gcd L P := hL.2 (Nat.gcd L P) ⟨max T₁ T₂, hdpos, hpd⟩
  have hge : Nat.gcd L P ≤ L := Nat.gcd_le_left P hLpos
  have heq : Nat.gcd L P = L := Nat.le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right L P

theorem leastEventualPeriod_unique {a : Nat → Nat} {L₁ L₂ : Nat}
    (h₁ : IsLeastEventualPeriod a L₁) (h₂ : IsLeastEventualPeriod a L₂) : L₁ = L₂ :=
  Nat.le_antisymm (h₁.2 L₂ h₂.1) (h₂.2 L₁ h₁.1)

theorem alignedMultiple_eq {a : Nat → Nat} {Q₁ Q₂ : Nat}
    (h₁ : IsAlignedMultiple a Q₁) (h₂ : IsAlignedMultiple a Q₂) (s : Nat) :
    a (Q₁ + s) = a (Q₂ + s) := by
  rcases h₁ with ⟨L₁, hleast₁, ⟨q₁, hq₁⟩, _, hper₁⟩
  rcases h₂ with ⟨L₂, hleast₂, ⟨q₂, hq₂⟩, _, hper₂⟩
  have hL : L₁ = L₂ := leastEventualPeriod_unique hleast₁ hleast₂
  subst hL
  let q := max q₁ q₂
  have h1 : a (Q₁ + s) = a (q * L₁ + s) := by
    have hidx : q * L₁ + s = (Q₁ + s) + (q - q₁) * L₁ := by
      have hq1_le : q₁ ≤ q := Nat.le_max_left q₁ q₂
      have hcomm : Q₁ = q₁ * L₁ := by rw [hq₁, Nat.mul_comm]
      have hadd : q₁ * L₁ + (q - q₁) * L₁ = q * L₁ := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hq1_le]
      omega
    rw [hidx]
    exact (eventualPeriod_add_mul hper₁ (Q₁ + s) (q - q₁) (by omega)).symm
  have h2 : a (Q₂ + s) = a (q * L₁ + s) := by
    have hidx : q * L₁ + s = (Q₂ + s) + (q - q₂) * L₁ := by
      have hq2_le : q₂ ≤ q := Nat.le_max_right q₁ q₂
      have hcomm : Q₂ = q₂ * L₁ := by rw [hq₂, Nat.mul_comm]
      have hadd : q₂ * L₁ + (q - q₂) * L₁ = q * L₁ := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hq2_le]
      omega
    rw [hidx]
    exact (eventualPeriod_add_mul hper₂ (Q₂ + s) (q - q₂) (by omega)).symm
  exact h1.trans h2.symm

/-- Polymorphic pure-to-aligned period theorem (Lemma 2.4(2)): if `f : Nat → α` is purely
`P`-periodic and eventually `L`-periodic from `Q` with `L ∣ Q`, then `f` is purely
`gcd L P`-periodic, hence `f (Q + s) = f s` for every `s`. -/
theorem pure_gcd_period_of_pure_and_eventual {α : Type} (f : Nat → α) {P L Q : Nat}
    (hP : 0 < P) (hL : 0 < L)
    (hpure : ∀ t : Nat, f (t + P) = f t)
    (hev : ∀ t : Nat, Q ≤ t → f (t + L) = f t) :
    ∀ t : Nat, f (t + Nat.gcd L P) = f t := by
  obtain ⟨x, y, hxy⟩ := bezout_nat L P hL
  intro t
  have hQP : Q ≤ t + Q * P := by
    have := Nat.le_mul_of_pos_right Q hP
    omega
  have h1 : f t = f (t + Q * P) := (purePeriod_add_mul hpure t Q).symm
  have h2 : f (t + Q * P) = f ((t + Q * P) + x * L) :=
    (eventualPeriod_add_mul hev (t + Q * P) x hQP).symm
  have hidx : (t + Q * P) + x * L = (t + Nat.gcd L P) + (Q + y) * P := by
    rw [Nat.add_mul]
    omega
  have h3 : f ((t + Nat.gcd L P) + (Q + y) * P) = f (t + Nat.gcd L P) :=
    purePeriod_add_mul hpure (t + Nat.gcd L P) (Q + y)
  exact (h1.trans (h2.trans (by rw [hidx]; exact h3))).symm

theorem aligned_of_pure_period_poly {α : Type} (f : Nat → α) {P L Q : Nat}
    (hP : 0 < P) (hL : 0 < L)
    (hpure : ∀ t : Nat, f (t + P) = f t)
    (hev : ∀ t : Nat, Q ≤ t → f (t + L) = f t)
    (hdiv : L ∣ Q) (s : Nat) :
    f (Q + s) = f s := by
  have hd_pure := pure_gcd_period_of_pure_and_eventual f hP hL hpure hev
  have hd_dvd : Nat.gcd L P ∣ Q := Nat.dvd_trans (Nat.gcd_dvd_left L P) hdiv
  rcases hd_dvd with ⟨q, hq⟩
  have hidx : Q + s = s + q * Nat.gcd L P := by
    rw [hq, Nat.mul_comm]
    omega
  rw [hidx]
  exact purePeriod_add_mul hd_pure s q

/-- Pure-to-aligned alignment for `Nat → Nat` sequences using `Spec.IsEventualPeriodFrom`. -/
theorem aligned_of_pure_period (f : Nat → Nat) {P L Q : Nat}
    (hP : 0 < P) (hpure : ∀ t : Nat, f (t + P) = f t)
    (hL : IsEventualPeriodFrom f L Q) (hdiv : L ∣ Q) (s : Nat) :
    f (Q + s) = f s :=
  aligned_of_pure_period_poly f hP hL.1 hpure hL.2 hdiv s

theorem aligned_eq_of_pure_proj {n K P Q : Nat}
    (hP : 0 < P) (hpure : ∀ t : Nat, rowProj n K (t + P) = rowProj n K t)
    (hQ : IsAlignedMultiple (selfBanningRow n) Q) (s : Nat) :
    rowProj n K (Q + s) = rowProj n K s := by
  rcases hQ with ⟨L, _, hdiv, hLpos, hper⟩
  have hproj_ev : IsEventualPeriodFrom (rowProj n K) L Q := by
    refine ⟨hLpos, fun t ht => ?_⟩
    simp only [rowProj, hper t ht]
  exact aligned_of_pure_period (rowProj n K) hP hpure hproj_ev hdiv s

theorem rowProj_eq_iff {n K t v : Nat} (hv : n ≤ v) (hvk : v < n + K) :
    rowProj n K t = v ↔ selfBanningRow n t = v := by
  cases n with
  | zero =>
    have h0 : selfBanningRow 0 t = 0 := selfBanningRow_zero_row t
    have hlt : selfBanningRow 0 t < K := by omega
    simp [rowProj, hlt]
  | succ n' =>
    unfold rowProj
    split
    · exact Iff.rfl
    · rename_i hnot
      constructor
      · intro h0
        omega
      · intro heq
        omega

theorem aligned_eq_of_pure_proj_lt {n K P Q t : Nat}
    (hP : 0 < P) (hpure : ∀ s : Nat, rowProj n K (s + P) = rowProj n K s)
    (hQ : IsAlignedMultiple (selfBanningRow n) Q)
    (hlt : selfBanningRow n t < n + K) :
    selfBanningRow n (Q + t) = selfBanningRow n t := by
  have hproj := aligned_eq_of_pure_proj hP hpure hQ t
  have hge := selfBanningRow_ge n t
  exact (rowProj_eq_iff hge hlt).1 (hproj.trans ((rowProj_eq_iff hge hlt).2 rfl))

/-! ### 6. Galois Adjunction and Backward Predecessor Exclusion over `Int` (Lemma 2.4(4)) -/

/-- Position `x : Int` is open (unoccupied by any smaller symbol) in `occ`. -/
def IsOpen (occ : Int → Bool) (x : Int) : Prop :=
  occ x = false

/-- `b` is the inverse greedy threshold predecessor `B(t)` of `t` with minimum gap `E`:
the greatest open integer `b ≤ t - E`. -/
def IsBStep (occ : Int → Bool) (E : Nat) (t b : Int) : Prop :=
  occ b = false ∧ b ≤ t - (E : Int) ∧ ∀ x : Int, b < x → x ≤ t - (E : Int) → occ x = true

/-- `f` is the forward greedy successor `F(u)` of `u` with minimum gap `E`:
the least open integer `f ≥ u + E`. -/
def IsFStep (occ : Int → Bool) (E : Nat) (u f : Int) : Prop :=
  occ f = false ∧ u + (E : Int) ≤ f ∧ ∀ x : Int, u + (E : Int) ≤ x → x < f → occ x = true

/-- Computable downward search from `x` for the greatest open integer within `fuel` steps. -/
def bStepAux (occ : Int → Bool) (x : Int) : Nat → Int
  | 0 => x
  | fuel + 1 => if occ x == false then x else bStepAux occ (x - 1) fuel

/-- Computable inverse greedy step `B(t)` with search budget `fuel`. -/
def bStepFuel (occ : Int → Bool) (fuel E : Nat) (t : Int) : Int :=
  bStepAux occ (t - (E : Int)) fuel

/-- `j`-fold iteration of `bStepFuel`. -/
def bStepIter (occ : Int → Bool) (fuel E : Nat) : Nat → Int → Int
  | 0, t => t
  | j + 1, t => bStepFuel occ fuel E (bStepIter occ fuel E j t)

theorem isBStepAux_spec (occ : Int → Bool) (fuel : Nat) (x : Int)
    (hex : ∃ k : Nat, k ≤ fuel ∧ occ (x - (k : Int)) = false) :
    occ (bStepAux occ x fuel) = false ∧
    bStepAux occ x fuel ≤ x ∧
    ∀ y : Int, bStepAux occ x fuel < y → y ≤ x → occ y = true := by
  induction fuel generalizing x with
  | zero =>
    rcases hex with ⟨k, hk, hopen⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [bStepAux, Int.ofNat_zero, Int.sub_zero] at hopen ⊢
    exact ⟨hopen, Int.le_refl x, fun y h1 h2 => by omega⟩
  | succ fuel ih =>
    unfold bStepAux
    cases hx : occ x with
    | false =>
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hx, Int.le_refl x, fun y h1 h2 => by omega⟩
    | true =>
      simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
      have hex' : ∃ k : Nat, k ≤ fuel ∧ occ ((x - 1) - (k : Int)) = false := by
        rcases hex with ⟨k, hk, hopen⟩
        cases k with
        | zero =>
          simp only [Int.ofNat_zero, Int.sub_zero] at hopen
          rw [hx] at hopen
          cases hopen
        | succ k' =>
          refine ⟨k', by omega, ?_⟩
          have hsub : (x - 1) - (k' : Int) = x - ((k' + 1 : Nat) : Int) := by omega
          rwa [hsub]
      obtain ⟨h1, h2, h3⟩ := ih (x - 1) hex'
      refine ⟨h1, by omega, ?_⟩
      intro y hy1 hy2
      by_cases hyx : y = x
      · rwa [hyx]
      · exact h3 y hy1 (by omega)

theorem isBStep_bStepFuel (occ : Int → Bool) (fuel E : Nat) (t : Int)
    (hex : ∃ k : Nat, k ≤ fuel ∧ occ (t - (E : Int) - (k : Int)) = false) :
    IsBStep occ E t (bStepFuel occ fuel E t) :=
  isBStepAux_spec occ fuel (t - (E : Int)) hex

theorem isBStep_bStepIter (occ : Int → Bool) (fuel E : Nat)
    (hopen : ∀ x : Int, ∃ k : Nat, k ≤ fuel ∧ occ (x - (k : Int)) = false)
    (t : Int) (j : Nat) :
    IsBStep occ E (bStepIter occ fuel E j t) (bStepIter occ fuel E (j + 1) t) :=
  isBStep_bStepFuel occ fuel E (bStepIter occ fuel E j t) (hopen _)

theorem isBStep_unique {occ : Int → Bool} {E : Nat} {t b₁ b₂ : Int}
    (h₁ : IsBStep occ E t b₁) (h₂ : IsBStep occ E t b₂) : b₁ = b₂ := by
  rcases Int.lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · have htrue := h₁.2.2 b₂ hlt h₂.2.1
    rw [h₂.1] at htrue
    cases htrue
  · exact heq
  · have htrue := h₂.2.2 b₁ hgt h₁.2.1
    rw [h₁.1] at htrue
    cases htrue

theorem isFStep_unique {occ : Int → Bool} {E : Nat} {u f₁ f₂ : Int}
    (h₁ : IsFStep occ E u f₁) (h₂ : IsFStep occ E u f₂) : f₁ = f₂ := by
  rcases Int.lt_trichotomy f₁ f₂ with hlt | heq | hgt
  · have htrue := h₂.2.2 f₁ h₁.2.1 hlt
    rw [h₁.1] at htrue
    cases htrue
  · exact heq
  · have htrue := h₁.2.2 f₂ h₂.2.1 hgt
    rw [h₂.1] at htrue
    cases htrue

theorem isBStep_mono {occ : Int → Bool} {E : Nat} {t₁ t₂ b₁ b₂ : Int}
    (hle : t₁ ≤ t₂) (h₁ : IsBStep occ E t₁ b₁) (h₂ : IsBStep occ E t₂ b₂) : b₁ ≤ b₂ := by
  by_cases hgt : b₂ < b₁
  · have htrue := h₂.2.2 b₁ hgt (by have := h₁.2.1; omega)
    rw [h₁.1] at htrue
    cases htrue
  · omega

theorem isBStep_shift {occ : Int → Bool} {E : Nat} {S t b : Int}
    (hshift : ∀ x : Int, occ (x + S) = occ x)
    (h : IsBStep occ E t b) : IsBStep occ E (t + S) (b + S) := by
  refine ⟨by rw [hshift]; exact h.1, by have := h.2.1; omega, ?_⟩
  intro y hy1 hy2
  have hsub : y = (y - S) + S := by omega
  rw [hsub, hshift]
  exact h.2.2 (y - S) (by omega) (by omega)

/-- Galois adjunction between forward greedy step `F` and inverse threshold step `B`:
for open `u, t`, `F(u) ≤ t ↔ u ≤ B(t)`. -/
theorem galois_fStep_bStep {occ : Int → Bool} {E : Nat} {u t f b : Int}
    (hu : IsOpen occ u) (ht : IsOpen occ t)
    (hF : IsFStep occ E u f) (hB : IsBStep occ E t b) :
    f ≤ t ↔ u ≤ b := by
  constructor
  · intro hft
    by_cases hgt : b < u
    · have htrue := hB.2.2 u hgt (by have := hF.2.1; omega)
      rw [hu] at htrue
      cases htrue
    · omega
  · intro hub
    by_cases hgt : t < f
    · have htrue := hF.2.2 t (by have := hB.2.1; omega) hgt
      rw [ht] at htrue
      cases htrue
    · omega

private theorem int_period_add_mul {α : Type} {f : Int → α} {P : Nat}
    (hper : ∀ x : Int, f (x + (P : Int)) = f x) (x : Int) (k : Nat) :
    f (x + ((k * P : Nat) : Int)) = f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : x + (((k + 1) * P : Nat) : Int) = (x + ((k * P : Nat) : Int)) + (P : Int) := by
      rw [Nat.succ_mul, Int.natCast_add, Int.add_assoc]
    rw [hidx, hper, ih]

private theorem int_period_of_nat_and_int {α : Type} {f : Int → α} {P d : Nat}
    (hP : 0 < P)
    (hperP : ∀ x : Int, f (x + (P : Int)) = f x)
    (hnatd : ∀ t : Nat, f ((t + d : Nat) : Int) = f (t : Int)) :
    ∀ x : Int, f (x + (d : Int)) = f x := by
  intro x
  let k := x.natAbs
  have hnonneg : 0 ≤ x + ((k * P : Nat) : Int) := by
    have hk : (k : Int) ≤ ((k * P : Nat) : Int) := by
      have : k ≤ k * P := Nat.le_mul_of_pos_right k hP
      omega
    have hx : -(k : Int) ≤ x := by omega
    omega
  let t := (x + ((k * P : Nat) : Int)).toNat
  have ht : (t : Int) = x + ((k * P : Nat) : Int) := Int.toNat_of_nonneg hnonneg
  have h1 : f (x + (d : Int)) = f ((x + (d : Int)) + ((k * P : Nat) : Int)) :=
    (int_period_add_mul hperP (x + (d : Int)) k).symm
  have h2 : (x + (d : Int)) + ((k * P : Nat) : Int) = ((t + d : Nat) : Int) := by
    rw [Int.natCast_add, ht]
    omega
  have h23 : f ((x + (d : Int)) + ((k * P : Nat) : Int)) = f (t : Int) := by
    rw [h2]
    exact hnatd t
  have h4 : f (t : Int) = f x := by
    rw [ht]
    exact int_period_add_mul hperP x k
  exact h1.trans (h23.trans h4)

private def maxNatAbs (f : Nat → Int) : Nat → Nat
  | 0 => (f 0).natAbs
  | k + 1 => max (maxNatAbs f k) (f (k + 1)).natAbs

private theorem le_maxNatAbs (f : Nat → Int) (k j : Nat) (hj : j ≤ k) :
    (f j).natAbs ≤ maxNatAbs f k := by
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact Nat.le_refl _
  | succ k ih =>
    simp only [maxNatAbs]
    by_cases hjk : j ≤ k
    · exact Nat.le_trans (ih hjk) (Nat.le_max_left _ _)
    · have : j = k + 1 := by omega
      subst this
      exact Nat.le_max_right _ _

/-- General envelope backward-exclusion theorem: if lower/upper backward envelopes `Lseq, Rseq`
bracket `r` at generation `0` (`Lseq 0 < r ≤ Rseq 0`), advance under the greedy gap `v + 1`
for `j < J`, and meet or cross at generation `J` (`Rseq J ≤ Lseq J`), then symbol `v` cannot
occur at `Q + r` for any aligned periodic multiple `Q` of `selfBanningRow n`. -/
theorem no_recurrence_of_envelope_merge
    {n v P r J : Nat} {occ : Int → Bool} {Lseq Rseq : Nat → Int}
    (hv : n ≤ v)
    (hP : 0 < P)
    (hper : ∀ x : Int, occ (x + (P : Int)) = occ x)
    (hmatch : ∀ t : Nat, occ (t : Int) = true ↔ selfBanningRow n t < v)
    (hL0 : Lseq 0 < (r : Int))
    (hR0 : (r : Int) ≤ Rseq 0)
    (hLopen : ∀ j : Nat, j < J → occ (Lseq j) = false)
    (hLstep : ∀ j : Nat, j < J → Lseq (j + 1) ≤ Lseq j - ((v + 1 : Nat) : Int))
    (hRstep : ∀ j : Nat, j < J →
      ∀ x : Int, Rseq (j + 1) < x → x ≤ Rseq j - ((v + 1 : Nat) : Int) → occ x = true)
    (hmerge : Rseq J ≤ Lseq J)
    {Q : Nat} (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + r) ≠ v := by
  intro hQr
  rcases hQ with ⟨L, _, hLdiv, hLpos, hLper⟩
  have hocc_nat_P : ∀ t : Nat, occ ((t + P : Nat) : Int) = occ (t : Int) := by
    intro t
    rw [Int.natCast_add]
    exact hper (t : Int)
  have hocc_nat_L : ∀ t : Nat, Q ≤ t → occ ((t + L : Nat) : Int) = occ (t : Int) := by
    intro t ht
    cases h1 : occ ((t + L : Nat) : Int) <;> cases h2 : occ (t : Int)
    · rfl
    · exfalso
      have hlt : selfBanningRow n t < v := (hmatch t).1 h2
      rw [← hLper t ht] at hlt
      have htrue := (hmatch (t + L)).2 hlt
      rw [h1] at htrue
      cases htrue
    · exfalso
      have hlt : selfBanningRow n (t + L) < v := (hmatch (t + L)).1 h1
      rw [hLper t ht] at hlt
      have htrue := (hmatch t).2 hlt
      rw [h2] at htrue
      cases htrue
    · rfl
  have hd_nat : ∀ t : Nat, occ ((t + Nat.gcd L P : Nat) : Int) = occ (t : Int) :=
    pure_gcd_period_of_pure_and_eventual (fun t => occ (t : Int)) hP hLpos hocc_nat_P hocc_nat_L
  have hd_int : ∀ x : Int, occ (x + (Nat.gcd L P : Int)) = occ x :=
    int_period_of_nat_and_int hP hper hd_nat
  have hocc_L : ∀ x : Int, occ (x + (L : Int)) = occ x := by
    rcases Nat.gcd_dvd_left L P with ⟨c, hc⟩
    intro x
    have hL_eq : L = c * Nat.gcd L P := by
      rw [Nat.mul_comm]
      exact hc
    have hc' : (L : Int) = ((c * Nat.gcd L P : Nat) : Int) := congrArg Nat.cast hL_eq
    rw [hc']
    exact int_period_add_mul hd_int x c
  have hocc_Q : ∀ x : Int, occ (x + (Q : Int)) = occ x := by
    rcases hLdiv with ⟨c, hc⟩
    intro x
    have hQ_eq : Q = c * L := by
      rw [Nat.mul_comm]
      exact hc
    have hc' : (Q : Int) = ((c * L : Nat) : Int) := congrArg Nat.cast hQ_eq
    rw [hc']
    exact int_period_add_mul hocc_L x c
  let M := maxNatAbs Lseq J + 2
  let S := Q + M * L
  have hocc_S : ∀ x : Int, occ (x + (S : Int)) = occ x := by
    intro x
    have hidx : x + (S : Int) = (x + (Q : Int)) + ((M * L : Nat) : Int) := by
      simp only [S, Int.natCast_add]
      omega
    rw [hidx, int_period_add_mul hocc_L, hocc_Q]
  have hS_lower : ∀ j : Nat, j ≤ J → ((Q + L : Nat) : Int) < (S : Int) + Lseq j := by
    intro j hj
    have habs : (Lseq j).natAbs ≤ maxNatAbs Lseq J := le_maxNatAbs Lseq J j hj
    have hML : maxNatAbs Lseq J + L + 1 ≤ M * L := by
      have h1 : maxNatAbs Lseq J ≤ maxNatAbs Lseq J * L := Nat.le_mul_of_pos_right _ hLpos
      have h2 : M * L = maxNatAbs Lseq J * L + 2 * L := Nat.add_mul _ 2 L
      omega
    have hLneg : -((maxNatAbs Lseq J : Nat) : Int) ≤ Lseq j := by omega
    simp only [S, Int.natCast_add]
    omega
  have hinv : ∀ j : Nat, j ≤ J →
      ∃ u : Nat, selfBanningRow n u = v ∧
        (S : Int) + Lseq j < (u : Int) ∧ (u : Int) ≤ (S : Int) + Rseq j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨S + r, ?_, ?_, ?_⟩
      · have hidx : S + r = (Q + r) + M * L := by omega
        rw [hidx, eventualPeriod_add_mul hLper (Q + r) M (by omega), hQr]
      · simp only [Int.natCast_add]; omega
      · simp only [Int.natCast_add]; omega
    | succ j ih =>
      intro hjJ
      have hj : j < J := by omega
      obtain ⟨u, hu_val, hu_lo, hu_hi⟩ := ih (by omega)
      have hQL_le : Q + L ≤ u := by
        have hlow := hS_lower j (by omega)
        omega
      have hex_prev : ∃ w : Nat, w < u ∧ selfBanningRow n w = v := by
        refine ⟨u - L, by omega, ?_⟩
        have hadd : (u - L) + L = u := by omega
        have hstep := hLper (u - L) (by omega)
        rw [hadd, hu_val] at hstep
        exact hstep.symm
      obtain ⟨u', hu'_lt, hu'_val, hu'_max⟩ := nat_exists_max_lt hex_prev
      have hgap : u' + (v + 1) ≤ u := by
        by_cases hle : u ≤ u' + v
        · exfalso
          have hban : IsBanned (selfBanningRow n) u v := ⟨u', hu'_lt, hle, hu'_val⟩
          rw [← hu_val] at hban
          exact selfBanningRow_not_banned n u hban
        · omega
      have hu'_open : occ (u' : Int) = false := by
        cases h : occ (u' : Int) with
        | false => rfl
        | true =>
          have hlt := (hmatch u').1 h
          omega
      have hbetween_occ : ∀ x : Nat, u' + (v + 1) ≤ x → x < u → occ (x : Int) = true := by
        intro x hx1 hx2
        apply (hmatch x).2
        by_cases hlt : selfBanningRow n x < v
        · exact hlt
        · exfalso
          have hnb : ¬ IsBanned (selfBanningRow n) x v := by
            rintro ⟨s, hsx, hdist, hsval⟩
            have hsu' : u' < s := by omega
            have hsu : s < u := by omega
            exact hu'_max s hsu' hsu hsval
          have hle := selfBanningRow_le_of_not_banned n x v hv hnb
          have hxv : selfBanningRow n x = v := by omega
          exact hu'_max x (by omega) hx2 hxv
      refine ⟨u', hu'_val, ?_, ?_⟩
      · by_cases hle : (u' : Int) ≤ (S : Int) + Lseq (j + 1)
        · exfalso
          have hLdec := hLstep j hj
          have hS_pos : 0 ≤ (S : Int) + Lseq j := by
            have := hS_lower j (by omega)
            omega
          let a := ((S : Int) + Lseq j).toNat
          have ha_eq : (a : Int) = (S : Int) + Lseq j := Int.toNat_of_nonneg hS_pos
          have ha_true : occ (a : Int) = true := hbetween_occ a (by omega) (by omega)
          have ha_false : occ (a : Int) = false := by
            rw [ha_eq, Int.add_comm, hocc_S (Lseq j)]
            exact hLopen j hj
          rw [ha_false] at ha_true
          cases ha_true
        · omega
      · by_cases hgt : (S : Int) + Rseq (j + 1) < (u' : Int)
        · exfalso
          let x := (u' : Int) - (S : Int)
          have hx_true : occ x = true := hRstep j hj x (by omega) (by omega)
          have hshift_eq : x + (S : Int) = (u' : Int) := by omega
          have hu'_true : occ (u' : Int) = true := by
            rw [← hshift_eq, hocc_S x]
            exact hx_true
          rw [hu'_open] at hu'_true
          cases hu'_true
        · omega
  obtain ⟨u, _, hlo, hhi⟩ := hinv J (Nat.le_refl J)
  omega

/-- Finite-horizon backward-chain merge exclusion using exact `IsBStep` chains up to generation `J`. -/
theorem no_recurrence_of_bchain_merge_upto
    {n v P r J : Nat} {rprev : Int} {occ : Int → Bool} {Lseq Rseq : Nat → Int}
    (hv : n ≤ v)
    (hP : 0 < P)
    (hper : ∀ x : Int, occ (x + (P : Int)) = occ x)
    (hmatch : ∀ t : Nat, occ (t : Int) = true ↔ selfBanningRow n t < v)
    (hrprev_open : occ rprev = false)
    (hrprev_lt : rprev < (r : Int))
    (hL0 : Lseq 0 = rprev)
    (hR0 : Rseq 0 = (r : Int))
    (hLstep : ∀ j : Nat, j < J → IsBStep occ (v + 1) (Lseq j) (Lseq (j + 1)))
    (hRstep : ∀ j : Nat, j < J → IsBStep occ (v + 1) (Rseq j) (Rseq (j + 1)))
    (hmerge : Lseq J = Rseq J)
    {Q : Nat} (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + r) ≠ v := by
  refine no_recurrence_of_envelope_merge (J := J) (Lseq := Lseq) (Rseq := Rseq)
    hv hP hper hmatch
    (by rw [hL0]; exact hrprev_lt)
    (by rw [hR0]; exact Int.le_refl _)
    ?_ ?_ ?_ (by rw [hmerge]; exact Int.le_refl _) hQ
  · intro j hj
    cases j with
    | zero => rw [hL0]; exact hrprev_open
    | succ j' => exact (hLstep j' (by omega)).1
  · intro j hj
    exact (hLstep j hj).2.1
  · intro j hj x hx1 hx2
    exact (hRstep j hj).2.2 x hx1 hx2

/-- Backward-chain merge exclusion (existential horizon `∃ J, Lseq J = Rseq J`). -/
theorem no_recurrence_of_bchain_merge
    {n v P r : Nat} {rprev : Int} {occ : Int → Bool} {Lseq Rseq : Nat → Int}
    (hv : n ≤ v)
    (hP : 0 < P)
    (hper : ∀ x : Int, occ (x + (P : Int)) = occ x)
    (hmatch : ∀ t : Nat, occ (t : Int) = true ↔ selfBanningRow n t < v)
    (hrprev_open : occ rprev = false)
    (hrprev_lt : rprev < (r : Int))
    (hL0 : Lseq 0 = rprev)
    (hR0 : Rseq 0 = (r : Int))
    (hLstep : ∀ j : Nat, IsBStep occ (v + 1) (Lseq j) (Lseq (j + 1)))
    (hRstep : ∀ j : Nat, IsBStep occ (v + 1) (Rseq j) (Rseq (j + 1)))
    (hmerge : ∃ J : Nat, Lseq J = Rseq J)
    {Q : Nat} (hQ : IsAlignedMultiple (selfBanningRow n) Q) :
    selfBanningRow n (Q + r) ≠ v := by
  rcases hmerge with ⟨J, hJ⟩
  exact no_recurrence_of_bchain_merge_upto hv hP hper hmatch hrprev_open hrprev_lt hL0 hR0
    (fun j _ => hLstep j) (fun j _ => hRstep j) hJ hQ

/-! ### 7. Pure Periodicity Boundary: Rows `n = 1` and `n = 2` (Lemma 2.5) -/

/-- Decidable bounded universal quantifier over `[0, k)`. -/
def allRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allRange k p

/-- Decidable bounded existential quantifier over `[0, k)`. -/
def anyRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyRange k p

theorem allRange_eq_true_iff (k : Nat) (p : Nat → Bool) :
    allRange k p = true ↔ ∀ i : Nat, i < k → p i = true := by
  induction k with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hprev⟩ i hi
      by_cases hik : i < k
      · exact hprev i hik
      · have : i = k := by omega
        rwa [this]
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (by omega)⟩

theorem anyRange_eq_true_iff (k : Nat) (p : Nat → Bool) :
    anyRange k p = true ↔ ∃ i : Nat, i < k ∧ p i = true := by
  induction k with
  | zero => simp [anyRange]
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨i, hi, hp⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, by omega, hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i < k
      · exact Or.inr ⟨i, hik, hp⟩
      · left
        have : i = k := by omega
        rwa [← this]

private def isBannedBefore (w : Nat → Nat) (t v : Nat) : Bool :=
  anyRange (min t v) (fun j => w (t - 1 - j) == v)

private def isBannedWrap (w : Nat → Nat) (P r v : Nat) : Bool :=
  anyRange v (fun j => w ((r + P - 1 - j) % P) == v)

private def checkPrefixWord (w : Nat → Nat) (n M : Nat) : Bool :=
  allRange M (fun t =>
    decide (n ≤ w t) && decide (w t ≤ M) &&
    !(isBannedBefore w t (w t)) &&
    allRange (w t - n) (fun k => isBannedBefore w t (n + k)))

private def checkPeriodicWord (w : Nat → Nat) (n P M : Nat) : Bool :=
  allRange P (fun r =>
    decide (n ≤ w r) && decide (w r ≤ M) &&
    !(isBannedWrap w P r (w r)) &&
    allRange (w r - n) (fun k => isBannedWrap w P r (n + k)))

private def checkMinimalPeriodWord (w : Nat → Nat) (P : Nat) : Bool :=
  allRange (P - 1) (fun j => anyRange P (fun r => w r != w ((r + (j + 1)) % P)))

private theorem sub_mod_eq_wrap (t P j : Nat) (hP : 0 < P) (hjt : j + 1 ≤ t) (hjP : j + 1 ≤ P) :
    (t - 1 - j) % P = (t % P + P - 1 - j) % P := by
  have hdecomp := Nat.div_add_mod t P
  have hrlt : t % P < P := Nat.mod_lt t hP
  by_cases hjr : j + 1 ≤ t % P
  · have h1 : t - 1 - j = (t % P - 1 - j) + P * (t / P) := by omega
    have h2 : t % P + P - 1 - j = (t % P - 1 - j) + P * 1 := by omega
    rw [h1, Nat.add_mul_mod_self_left, h2, Nat.add_mul_mod_self_left]
  · have hqpos : 1 ≤ t / P := by
      cases hq : t / P with
      | zero => rw [hq, Nat.mul_zero] at hdecomp; omega
      | succ _ => omega
    have h1 : t - 1 - j = (t % P + P - 1 - j) + P * (t / P - 1) := by
      have hmul : P * (t / P - 1) + P = P * (t / P) := by
        cases hq : t / P with
        | zero => omega
        | succ q' => rw [Nat.mul_succ]; simp
      omega
    rw [h1, Nat.add_mul_mod_self_left]

private theorem isBanned_periodic_of_lt (w : Nat → Nat) (P t v : Nat)
    (htP : t < P) :
    IsBanned (fun k => w (k % P)) t v ↔ isBannedBefore w t v = true := by
  rw [isBannedBefore, anyRange_eq_true_iff]
  constructor
  · rintro ⟨s, hst, hdist, hval⟩
    refine ⟨t - 1 - s, by omega, ?_⟩
    have hidx : t - 1 - (t - 1 - s) = s := by omega
    have hsmod : s % P = s := Nat.mod_eq_of_lt (by omega)
    rw [hidx, ← hsmod]
    simp [hval]
  · rintro ⟨j, hj, hbeq⟩
    have hval : w (t - 1 - j) = v := beq_iff_eq.1 hbeq
    have hsmod : (t - 1 - j) % P = t - 1 - j := Nat.mod_eq_of_lt (by omega)
    refine ⟨t - 1 - j, by omega, by omega, ?_⟩
    dsimp only
    rw [hsmod, hval]

private theorem isBanned_periodic_of_ge (w : Nat → Nat) (P M t v : Nat)
    (hP : 0 < P) (hMP : M ≤ P) (hMt : M ≤ t) (hvM : v ≤ M) :
    IsBanned (fun k => w (k % P)) t v ↔ isBannedWrap w P (t % P) v = true := by
  rw [isBannedWrap, anyRange_eq_true_iff]
  constructor
  · rintro ⟨s, hst, hdist, hval⟩
    let j := t - 1 - s
    refine ⟨j, by omega, ?_⟩
    have hsub : t - 1 - j = s := by omega
    have hmod := sub_mod_eq_wrap t P j hP (by omega) (by omega)
    rw [hsub] at hmod
    rw [← hmod]
    simp [hval]
  · rintro ⟨j, hj, hbeq⟩
    have hval : w ((t % P + P - 1 - j) % P) = v := beq_iff_eq.1 hbeq
    have hmod := sub_mod_eq_wrap t P j hP (by omega) (by omega)
    refine ⟨t - 1 - j, by omega, by omega, ?_⟩
    dsimp only
    rw [hmod, hval]

private theorem selfBanningRow_eq_periodic_of_check (w : Nat → Nat) (n P M : Nat)
    (hP : 0 < P) (hMP : M ≤ P)
    (hpre : checkPrefixWord w n M = true)
    (hper : checkPeriodicWord w n P M = true) :
    ∀ t : Nat, selfBanningRow n t = w (t % P) := by
  have hspec : IsSelfBanningRow n (fun t => w (t % P)) := by
    intro t
    dsimp only
    by_cases htM : t < M
    · have hrow := (allRange_eq_true_iff M _).1 hpre t htM
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrow
      rcases hrow with ⟨⟨⟨hge, hle⟩, hnb⟩, hlt⟩
      have htmod : t % P = t := Nat.mod_eq_of_lt (by omega)
      rw [htmod]
      refine ⟨hge, ?_, ?_⟩
      · intro hban
        have htrue := (isBanned_periodic_of_lt w P t (w t) (by omega)).1 hban
        rw [hnb] at htrue
        cases htrue
      · intro v hvn hvw
        have hk := (allRange_eq_true_iff (w t - n) _).1 hlt (v - n) (by omega)
        have hnk : n + (v - n) = v := by omega
        rw [hnk] at hk
        exact (isBanned_periodic_of_lt w P t v (by omega)).2 hk
    · have hMt : M ≤ t := by omega
      have hrlt : t % P < P := Nat.mod_lt t hP
      have hrow := (allRange_eq_true_iff P _).1 hper (t % P) hrlt
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrow
      rcases hrow with ⟨⟨⟨hge, hle⟩, hnb⟩, hlt⟩
      refine ⟨hge, ?_, ?_⟩
      · intro hban
        have htrue := (isBanned_periodic_of_ge w P M t (w (t % P)) hP hMP hMt hle).1 hban
        rw [hnb] at htrue
        cases htrue
      · intro v hvn hvw
        have hk := (allRange_eq_true_iff (w (t % P) - n) _).1 hlt (v - n) (by omega)
        have hnk : n + (v - n) = v := by omega
        rw [hnk] at hk
        exact (isBanned_periodic_of_ge w P M t v hP hMP hMt (by omega)).2 hk
  have heq : selfBanningRow n = fun t => w (t % P) :=
    isSelfBanningRow_unique (selfBanningRow_spec n) hspec
  intro t
  exact congrFun heq t

private theorem isPureAndLeastPeriod_of_check (w : Nat → Nat) (n P M : Nat)
    (hP : 0 < P) (hMP : M ≤ P)
    (hpre : checkPrefixWord w n M = true)
    (hper : checkPeriodicWord w n P M = true)
    (hmin : checkMinimalPeriodWord w P = true) :
    IsEventualPeriodFrom (selfBanningRow n) P 0 ∧
    IsLeastEventualPeriod (selfBanningRow n) P := by
  have heq := selfBanningRow_eq_periodic_of_check w n P M hP hMP hpre hper
  have hpure : IsEventualPeriodFrom (selfBanningRow n) P 0 := by
    refine ⟨hP, fun t _ => ?_⟩
    rw [heq (t + P), heq t, Nat.add_mod_right]
  refine ⟨hpure, ⟨0, hpure⟩, ?_⟩
  intro L' hL'
  rcases hL' with ⟨T, hL'pos, hL'per⟩
  by_cases hlt : L' < P
  · exfalso
    have hj := (allRange_eq_true_iff (P - 1) _).1 hmin (L' - 1) (by omega)
    obtain ⟨r, hrlt, hne⟩ := (anyRange_eq_true_iff P _).1 hj
    have hL'eq : L' - 1 + 1 = L' := by omega
    rw [hL'eq] at hne
    have hTP : T ≤ r + T * P := by
      have := Nat.le_mul_of_pos_right T hP
      omega
    have ha1 : selfBanningRow n (r + T * P) = w r := by
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
    have ha2 : selfBanningRow n (r + T * P + L') = w ((r + L') % P) := by
      have hidx : r + T * P + L' = (r + L') + T * P := by omega
      rw [hidx, heq, Nat.add_mul_mod_self_right]
    have hEq := hL'per (r + T * P) hTP
    rw [ha1, ha2] at hEq
    simp [hEq] at hne
  · omega

/-- Periodic 4-term word `[1, 2, 1, 3]` for row `n = 1` (OEIS A364447). -/
def row1Word : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 3
  | _ => 0

private theorem row1_checkPrefix : checkPrefixWord row1Word 1 3 = true := by decide
private theorem row1_checkPeriodic : checkPeriodicWord row1Word 1 4 3 = true := by decide
private theorem row1_checkMinimal : checkMinimalPeriodWord row1Word 4 = true := by decide

/-- Row `n = 1` equals `row1Word (t % 4)` for every `t : Nat`. -/
theorem selfBanningRow_one_eq (t : Nat) : selfBanningRow 1 t = row1Word (t % 4) :=
  selfBanningRow_eq_periodic_of_check row1Word 1 4 3 (by decide) (by decide)
    row1_checkPrefix row1_checkPeriodic t

/-- Row `n = 1` is purely periodic from `0` with least eventual period `4`. -/
theorem row_one_purely_periodic :
    IsEventualPeriodFrom (selfBanningRow 1) 4 0 ∧
    IsLeastEventualPeriod (selfBanningRow 1) 4 :=
  isPureAndLeastPeriod_of_check row1Word 1 4 3 (by decide) (by decide)
    row1_checkPrefix row1_checkPeriodic row1_checkMinimal

/-- Periodic 36-term word for row `n = 2` (OEIS A399708). -/
def row2Word : Nat → Nat
  | 0 => 2  | 1 => 3  | 2 => 4  | 3 => 2  | 4 => 5  | 5 => 3
  | 6 => 2  | 7 => 4  | 8 => 6  | 9 => 2  | 10 => 3 | 11 => 5
  | 12 => 2 | 13 => 4 | 14 => 3 | 15 => 2 | 16 => 6 | 17 => 5
  | 18 => 2 | 19 => 3 | 20 => 4 | 21 => 2 | 22 => 7 | 23 => 3
  | 24 => 2 | 25 => 4 | 26 => 5 | 27 => 2 | 28 => 3 | 29 => 6
  | 30 => 2 | 31 => 4 | 32 => 3 | 33 => 2 | 34 => 5 | 35 => 7
  | _ => 0

private theorem row2_checkPrefix : checkPrefixWord row2Word 2 7 = true := by decide
private theorem row2_checkPeriodic : checkPeriodicWord row2Word 2 36 7 = true := by decide
private theorem row2_checkMinimal : checkMinimalPeriodWord row2Word 36 = true := by decide

/-- Row `n = 2` equals `row2Word (t % 36)` for every `t : Nat`. -/
theorem selfBanningRow_two_eq (t : Nat) : selfBanningRow 2 t = row2Word (t % 36) :=
  selfBanningRow_eq_periodic_of_check row2Word 2 36 7 (by decide) (by decide)
    row2_checkPrefix row2_checkPeriodic t

/-- Row `n = 2` is purely periodic from `0` with least eventual period `36`. -/
theorem row_two_purely_periodic :
    IsEventualPeriodFrom (selfBanningRow 2) 36 0 ∧
    IsLeastEventualPeriod (selfBanningRow 2) 36 :=
  isPureAndLeastPeriod_of_check row2Word 2 36 7 (by decide) (by decide)
    row2_checkPrefix row2_checkPeriodic row2_checkMinimal

end SelfBanningRowsOpeningRunDeparture
