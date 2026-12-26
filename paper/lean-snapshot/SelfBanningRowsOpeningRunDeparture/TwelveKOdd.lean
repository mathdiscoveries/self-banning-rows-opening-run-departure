/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.TwelveKChecker

/-!
# Certified Odd-`k` Left-Path & Terminal Regime Tables (`TwelveKOdd`)

Declarative 35 odd-`k` left-path regimes and 4 terminal-`R` upper-envelope groups
verified in pure Lean 4 kernel `decide` against `TwelveKChecker` for all odd `k = 2 * m + 1 ≥ 7`.
Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

def oddRegimes : List RegimeSpec := [
  ⟨0,0,0,0,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨2,0,1⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨0,1,0,1,[⟨-1,-2,[⟨⟨0,0,1⟩,[4,3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨0,2,2,1,[⟨-1,-1,[⟨⟨0,3,-1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨2,1,1⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨2,2,3,1,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-6,3,-4⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨3,2,3,2,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨3,0,2⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨0,0,1⟩,[3]⟩,⟨⟨1,0,1⟩,[2]⟩]⟩]⟩,
  ⟨3,3,4,1,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-6,3,-4⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-6,2,-3⟩,[3]⟩,⟨⟨-2,1,-1⟩,[2]⟩]⟩]⟩,
  ⟨4,2,4,2,[⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨6,0,2⟩,[4]⟩,⟨⟨6,0,3⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨2,0,1⟩,[3,2]⟩]⟩]⟩,
  ⟨4,3,4,3,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨0,0,1⟩,[2,4]⟩]⟩,⟨-2,-2,[⟨⟨2,0,2⟩,[2]⟩]⟩]⟩,
  ⟨4,4,6,2,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-4,1,-2⟩,[2]⟩,⟨⟨-12,3,-8⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨-2,1,-1⟩,[2]⟩]⟩]⟩,
  ⟨6,3,6,3,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨2,0,1⟩,[2]⟩,⟨⟨6,0,1⟩,[4]⟩]⟩,⟨-2,-3,[⟨⟨4,0,2⟩,[2]⟩,⟨⟨6,0,3⟩,[3]⟩]⟩]⟩,
  ⟨6,4,6,4,[⟨-3,-2,[]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨0,0,1⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨0,0,1⟩,[4]⟩,⟨⟨4,0,3⟩,[2]⟩]⟩]⟩,
  ⟨6,5,8,3,[⟨-2,-2,[⟨⟨-12,2,-8⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-12,2,-7⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨-18,3,-11⟩,[4]⟩,⟨⟨-2,1,-1⟩,[2]⟩]⟩]⟩,
  ⟨8,4,8,4,[⟨-2,-2,[⟨⟨4,0,0⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨4,0,1⟩,[3]⟩]⟩,⟨-1,-1,[⟨⟨6,0,2⟩,[4]⟩]⟩]⟩,
  ⟨8,5,8,5,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨4,0,3⟩,[2,3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨8,6,8,6,[⟨-1,-2,[⟨⟨0,0,1⟩,[4,2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨4,0,4⟩,[2]⟩,⟨⟨4,0,5⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨8,7,9,4,[⟨-1,-2,[⟨⟨-24,3,-16⟩,[4]⟩,⟨⟨-12,2,-8⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨-4,1,-2⟩,[2]⟩,⟨⟨-12,2,-7⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨9,5,9,5,[⟨-1,-2,[⟨⟨3,0,-1⟩,[4]⟩,⟨⟨6,0,2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨5,0,3⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨9,6,10,4,[⟨-1,-1,[⟨⟨-24,3,-16⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨-18,2,-11⟩,[3]⟩]⟩,⟨-1,-1,[⟨⟨-4,1,-2⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨10,5,10,5,[⟨-1,-1,[⟨⟨6,0,-1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨2,0,-1⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨6,0,3⟩,[1,2]⟩]⟩,⟨-2,-2,[⟨⟨2,0,0⟩,[3]⟩]⟩]⟩,
  ⟨10,6,10,7,[⟨-2,-3,[⟨⟨-8,1,-5⟩,[2]⟩,⟨⟨-24,3,-18⟩,[4]⟩]⟩,⟨-3,-3,[⟨⟨-18,2,-12⟩,[3]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨-18,2,-10⟩,[3]⟩]⟩]⟩,
  ⟨10,8,12,5,[⟨-2,-2,[⟨⟨-8,1,-5⟩,[2]⟩]⟩,⟨-2,-3,[⟨⟨-30,3,-21⟩,[4]⟩,⟨⟨-18,2,-12⟩,[3]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨-18,2,-10⟩,[3]⟩]⟩]⟩,
  ⟨12,6,12,6,[⟨-2,-2,[⟨⟨4,0,1⟩,[2]⟩]⟩,⟨-2,-3,[⟨⟨6,0,-3⟩,[4]⟩,⟨⟨6,0,2⟩,[2]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨6,0,2⟩,[3]⟩]⟩]⟩,
  ⟨12,7,12,7,[⟨-2,-2,[⟨⟨4,0,2⟩,[2]⟩]⟩,⟨-2,-2,[⟨⟨6,0,0⟩,[4]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨2,0,2⟩,[2]⟩]⟩]⟩,
  ⟨12,8,12,8,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨6,0,3⟩,[1,4]⟩]⟩,⟨-2,-2,[⟨⟨0,0,2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨12,9,12,9,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨0,0,4⟩,[4,3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨12,10,14,8,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-36,3,-22⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨-10,1,-5⟩,[2]⟩]⟩]⟩,
  ⟨14,9,15,8,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-42,3,-26⟩,[4]⟩]⟩]⟩,
  ⟨15,9,15,9,[⟨-1,-2,[⟨⟨6,0,3⟩,[1,3]⟩]⟩,⟨-2,-2,[⟨⟨1,0,1⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨3,0,1⟩,[4]⟩]⟩]⟩,
  ⟨15,10,16,7,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-30,2,-18⟩,[3]⟩,⟨⟨-14,1,-8⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-42,3,-26⟩,[4]⟩]⟩]⟩,
  ⟨16,8,16,8,[⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨2,0,-2⟩,[3]⟩,⟨⟨2,0,0⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨6,0,-1⟩,[4]⟩,⟨⟨6,0,3⟩,[2]⟩]⟩]⟩,
  ⟨16,9,16,9,[⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨2,0,0⟩,[3]⟩,⟨⟨2,0,1⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,2⟩,[4]⟩]⟩]⟩,
  ⟨16,10,16,10,[⟨-1,-1,[⟨⟨0,0,1⟩,[2]⟩]⟩,⟨-1,-2,[⟨⟨2,0,2⟩,[3,2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨16,11,16,11,[⟨-1,-1,[⟨⟨0,0,1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨16,12,18,9,[⟨-1,-2,[⟨⟨-16,1,-9⟩,[2]⟩,⟨⟨-48,3,-32⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨-14,1,-8⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩]⟩,
  ⟨18,10,18,10,[⟨-1,-2,[⟨⟨2,0,1⟩,[2]⟩,⟨⟨6,0,-2⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨4,0,2⟩,[2]⟩]⟩,⟨-2,-1,[]⟩]⟩
]

def termOddGroups : List (Int × Int × GroupSpec) := [
  (0,3,⟨4,2,[⟨⟨0,0,1⟩,[1,2]⟩,⟨⟨6,0,3⟩,[3]⟩]⟩),
  (1,0,⟨2,1,[⟨⟨2,0,2⟩,[2]⟩,⟨⟨6,0,1⟩,[4]⟩]⟩),
  (1,1,⟨1,-1,[⟨⟨4,0,3⟩,[2]⟩,⟨⟨6,0,3⟩,[3,1]⟩]⟩),
  (1,2,⟨-1,-1,[⟨⟨6,0,3⟩,[1]⟩]⟩)
]

private theorem odd_links_ok : checkRegimeLinks 1 3 oddRegimes = true := by decide
private theorem odd_chunk_0 : ((oddRegimes.drop 0).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_4 : ((oddRegimes.drop 4).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_8 : ((oddRegimes.drop 8).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_12 : ((oddRegimes.drop 12).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_16 : ((oddRegimes.drop 16).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_20 : ((oddRegimes.drop 20).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_24 : ((oddRegimes.drop 24).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_28 : ((oddRegimes.drop 28).take 4).all (checkRegime 1 3) = true := by decide
private theorem odd_chunk_32 : (oddRegimes.drop 32).all (checkRegime 1 3) = true := by decide

theorem term_odd_ok : checkTerminalR 1 3 termOddGroups = true := by decide

private theorem list_all_of_chunks_odd {α : Type} {p : α → Bool} {xs : List α} {s : Nat}
    (h1 : (xs.take s).all p = true) (h2 : (xs.drop s).all p = true) : xs.all p = true := by
  have heq : xs = xs.take s ++ xs.drop s := (List.take_append_drop s xs).symm
  rw [heq, List.all_append, h1, h2]; rfl

theorem odd_valid : checkRegimeChain 1 3 oddRegimes = true := by
  unfold checkRegimeChain; rw [Bool.and_eq_true]; refine ⟨odd_links_ok, ?_⟩
  have h_32 : (oddRegimes.drop 32).all (checkRegime 1 3) = true := odd_chunk_32
  have h_28 : (oddRegimes.drop 28).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_28
    · simpa [List.drop_drop] using h_32
  have h_24 : (oddRegimes.drop 24).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_24
    · simpa [List.drop_drop] using h_28
  have h_20 : (oddRegimes.drop 20).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_20
    · simpa [List.drop_drop] using h_24
  have h_16 : (oddRegimes.drop 16).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_16
    · simpa [List.drop_drop] using h_20
  have h_12 : (oddRegimes.drop 12).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_12
    · simpa [List.drop_drop] using h_16
  have h_8 : (oddRegimes.drop 8).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_8
    · simpa [List.drop_drop] using h_12
  have h_4 : (oddRegimes.drop 4).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_4
    · simpa [List.drop_drop] using h_8
  have h_0 : (oddRegimes.drop 0).all (checkRegime 1 3) = true := by
    apply list_all_of_chunks_odd (s := 4)
    · exact odd_chunk_0
    · simpa [List.drop_drop] using h_4
  simpa using h_0

end SelfBanningRowsOpeningRunDeparture
