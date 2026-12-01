/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SelfBanningRowsOpeningRunDeparture.TwelveKChecker

/-!
# Certified Even-`k` Left-Path & Terminal Regime Tables (`TwelveKEven`)

Declarative 34 even-`k` left-path regimes and 4 terminal-`R` upper-envelope groups
verified in pure Lean 4 kernel `decide` against `TwelveKChecker` for all even `k = 2 * m ≥ 6`.
Zero `sorry`, zero `axiom`, zero `native_decide`, zero Mathlib imports.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SelfBanningRowsOpeningRunDeparture

def evenRegimes : List RegimeSpec := [
  ⟨0,0,0,0,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨2,0,0⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨0,1,0,1,[⟨-1,-2,[⟨⟨0,0,1⟩,[4,3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨0,2,2,0,[⟨-1,-1,[⟨⟨0,3,-1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨2,1,0⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨2,1,3,-1,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-6,3,-1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨3,0,3,0,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨3,0,-1⟩,[4]⟩]⟩,⟨-1,-2,[⟨⟨6,0,0⟩,[1,3]⟩]⟩,⟨-2,-2,[⟨⟨1,0,0⟩,[2]⟩]⟩]⟩,
  ⟨3,1,4,-1,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-6,3,-1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-6,2,0⟩,[3]⟩,⟨⟨-2,1,0⟩,[2]⟩]⟩]⟩,
  ⟨4,0,4,0,[⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨6,0,-1⟩,[4]⟩,⟨⟨6,0,0⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨2,0,0⟩,[3,2]⟩]⟩]⟩,
  ⟨4,1,4,1,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨0,0,1⟩,[2,4]⟩]⟩,⟨-2,-2,[⟨⟨2,0,1⟩,[2]⟩]⟩]⟩,
  ⟨4,2,6,-1,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-4,1,0⟩,[2]⟩,⟨⟨-12,3,-2⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨-2,1,0⟩,[2]⟩]⟩]⟩,
  ⟨6,0,6,0,[⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨2,0,0⟩,[2]⟩,⟨⟨6,0,-2⟩,[4]⟩]⟩,⟨-2,-3,[⟨⟨4,0,0⟩,[2]⟩,⟨⟨6,0,0⟩,[3]⟩]⟩]⟩,
  ⟨6,1,6,1,[⟨-3,-2,[]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨0,0,1⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨0,0,1⟩,[4]⟩,⟨⟨4,0,1⟩,[2]⟩]⟩]⟩,
  ⟨6,2,8,-1,[⟨-2,-2,[⟨⟨-12,2,-2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-12,2,-1⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨-18,3,-2⟩,[4]⟩,⟨⟨-2,1,0⟩,[2]⟩]⟩]⟩,
  ⟨8,0,8,0,[⟨-2,-2,[⟨⟨4,0,-2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨4,0,-1⟩,[3]⟩]⟩,⟨-1,-1,[⟨⟨6,0,-1⟩,[4]⟩]⟩]⟩,
  ⟨8,1,8,1,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨4,0,1⟩,[2,3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨8,2,8,2,[⟨-1,-2,[⟨⟨0,0,1⟩,[4,2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨4,0,2⟩,[2]⟩,⟨⟨4,0,3⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨8,3,9,0,[⟨-1,-2,[⟨⟨-24,3,-4⟩,[4]⟩,⟨⟨-12,2,-2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨-4,1,0⟩,[2]⟩,⟨⟨-12,2,-1⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨9,1,9,1,[⟨-1,-2,[⟨⟨3,0,-1⟩,[4]⟩,⟨⟨6,0,0⟩,[3]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨5,0,1⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨9,2,10,-1,[⟨-1,-1,[⟨⟨-24,3,-4⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨-18,2,-2⟩,[3]⟩]⟩,⟨-1,-1,[⟨⟨-4,1,0⟩,[2]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨10,0,10,0,[⟨-1,-1,[⟨⟨6,0,-4⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨2,0,-2⟩,[3]⟩]⟩,⟨-1,-2,[⟨⟨6,0,0⟩,[1,2]⟩]⟩,⟨-2,-2,[⟨⟨2,0,-1⟩,[3]⟩]⟩]⟩,
  ⟨10,1,10,2,[⟨-2,-3,[⟨⟨-8,1,-1⟩,[2]⟩,⟨⟨-24,3,-6⟩,[4]⟩]⟩,⟨-3,-3,[⟨⟨-18,2,-3⟩,[3]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨-18,2,-1⟩,[3]⟩]⟩]⟩,
  ⟨10,3,12,-1,[⟨-2,-2,[⟨⟨-8,1,-1⟩,[2]⟩]⟩,⟨-2,-3,[⟨⟨-30,3,-6⟩,[4]⟩,⟨⟨-18,2,-3⟩,[3]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨-18,2,-1⟩,[3]⟩]⟩]⟩,
  ⟨12,0,12,0,[⟨-2,-2,[⟨⟨4,0,-1⟩,[2]⟩]⟩,⟨-2,-3,[⟨⟨6,0,-6⟩,[4]⟩,⟨⟨6,0,-1⟩,[2]⟩]⟩,⟨-3,-2,[]⟩,⟨-2,-2,[⟨⟨6,0,-1⟩,[3]⟩]⟩]⟩,
  ⟨12,1,12,1,[⟨-2,-2,[⟨⟨4,0,0⟩,[2]⟩]⟩,⟨-2,-2,[⟨⟨6,0,-3⟩,[4]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨2,0,1⟩,[2]⟩]⟩]⟩,
  ⟨12,2,12,2,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨6,0,0⟩,[1,4]⟩]⟩,⟨-2,-2,[⟨⟨0,0,2⟩,[3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨12,3,12,3,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨0,0,4⟩,[4,3]⟩]⟩,⟨-2,-1,[]⟩]⟩,
  ⟨12,4,14,1,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-36,3,-4⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨-10,1,0⟩,[2]⟩]⟩]⟩,
  ⟨14,2,15,1,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨-42,3,-5⟩,[4]⟩]⟩]⟩,
  ⟨15,2,16,-1,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨-30,2,-3⟩,[3]⟩,⟨⟨-14,1,-1⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨-42,3,-5⟩,[4]⟩]⟩]⟩,
  ⟨16,0,16,0,[⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-2,[⟨⟨2,0,-3⟩,[3]⟩,⟨⟨2,0,-1⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨6,0,-4⟩,[4]⟩,⟨⟨6,0,0⟩,[2]⟩]⟩]⟩,
  ⟨16,1,16,1,[⟨-2,-1,[]⟩,⟨-1,-2,[⟨⟨2,0,-1⟩,[3]⟩,⟨⟨2,0,0⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,-1⟩,[4]⟩]⟩]⟩,
  ⟨16,2,16,2,[⟨-1,-1,[⟨⟨0,0,1⟩,[2]⟩]⟩,⟨-1,-2,[⟨⟨2,0,1⟩,[3,2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨16,3,16,3,[⟨-1,-1,[⟨⟨0,0,1⟩,[4]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨16,4,18,0,[⟨-1,-2,[⟨⟨-16,1,-1⟩,[2]⟩,⟨⟨-48,3,-8⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨-14,1,-1⟩,[2]⟩]⟩,⟨-2,-1,[]⟩,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩]⟩,
  ⟨18,1,18,1,[⟨-1,-2,[⟨⟨2,0,0⟩,[2]⟩,⟨⟨6,0,-5⟩,[4]⟩]⟩,⟨-2,-2,[⟨⟨4,0,0⟩,[2]⟩]⟩,⟨-2,-1,[]⟩]⟩
]

def termEvenGroups : List (Int × Int × GroupSpec) := [
  (0,3,⟨4,2,[⟨⟨0,0,1⟩,[1,2]⟩,⟨⟨6,0,0⟩,[3]⟩]⟩),
  (1,0,⟨2,1,[⟨⟨2,0,1⟩,[2]⟩,⟨⟨6,0,-2⟩,[4]⟩]⟩),
  (1,1,⟨1,-1,[⟨⟨4,0,1⟩,[2]⟩,⟨⟨6,0,0⟩,[3,1]⟩]⟩),
  (1,2,⟨-1,-1,[⟨⟨6,0,0⟩,[1]⟩]⟩)
]

private theorem even_links_ok : checkRegimeLinks 0 3 evenRegimes = true := by decide
private theorem even_chunk_0 : ((evenRegimes.drop 0).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_4 : ((evenRegimes.drop 4).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_8 : ((evenRegimes.drop 8).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_12 : ((evenRegimes.drop 12).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_16 : ((evenRegimes.drop 16).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_20 : ((evenRegimes.drop 20).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_24 : ((evenRegimes.drop 24).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_28 : ((evenRegimes.drop 28).take 4).all (checkRegime 0 3) = true := by decide
private theorem even_chunk_32 : (evenRegimes.drop 32).all (checkRegime 0 3) = true := by decide

theorem term_even_ok : checkTerminalR 0 3 termEvenGroups = true := by decide

private theorem list_all_of_chunks_even {α : Type} {p : α → Bool} {xs : List α} {s : Nat}
    (h1 : (xs.take s).all p = true) (h2 : (xs.drop s).all p = true) : xs.all p = true := by
  have heq : xs = xs.take s ++ xs.drop s := (List.take_append_drop s xs).symm
  rw [heq, List.all_append, h1, h2]; rfl

theorem even_valid : checkRegimeChain 0 3 evenRegimes = true := by
  unfold checkRegimeChain; rw [Bool.and_eq_true]; refine ⟨even_links_ok, ?_⟩
  have h_32 : (evenRegimes.drop 32).all (checkRegime 0 3) = true := even_chunk_32
  have h_28 : (evenRegimes.drop 28).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_28
    · simpa [List.drop_drop] using h_32
  have h_24 : (evenRegimes.drop 24).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_24
    · simpa [List.drop_drop] using h_28
  have h_20 : (evenRegimes.drop 20).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_20
    · simpa [List.drop_drop] using h_24
  have h_16 : (evenRegimes.drop 16).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_16
    · simpa [List.drop_drop] using h_20
  have h_12 : (evenRegimes.drop 12).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_12
    · simpa [List.drop_drop] using h_16
  have h_8 : (evenRegimes.drop 8).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_8
    · simpa [List.drop_drop] using h_12
  have h_4 : (evenRegimes.drop 4).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_4
    · simpa [List.drop_drop] using h_8
  have h_0 : (evenRegimes.drop 0).all (checkRegime 0 3) = true := by
    apply list_all_of_chunks_even (s := 4)
    · exact even_chunk_0
    · simpa [List.drop_drop] using h_4
  simpa using h_0

end SelfBanningRowsOpeningRunDeparture
