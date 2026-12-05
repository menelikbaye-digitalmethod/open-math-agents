import Mathlib

/-!
# OEIS A329576: exactly seven prime pairwise sums among any 6 consecutive terms

Source: https://oeis.org/A329576
Credit: Sudharsan Rajendiran

A329576 is the lexicographically earliest sequence of distinct positive integers such that for all
`n ≥ 1` exactly seven of the 15 sums `a(n+i) + a(n+j)`, `0 ≤ i < j < 6`, are prime (counted with
multiplicity). It begins 1, 2, 3, 4, 5, 8, 11, 26, 15, 9, 14, 32, 17, 20, 21, ... The OEIS entry states the conjecture that it is a permutation of
the positive integers.

Conventions: a candidate sequence is `c : ℕ → ℕ` with `c k = a(k+1)` (0-indexed). `Valid c` says
all terms are positive, pairwise distinct, and every window `c n, ..., c (n+5)` has exactly 7 prime
pairwise sums. `LexLeast c` says no valid sequence is lexicographically smaller. A lexicographically
least valid sequence is unique, so the conjecture is stated as: there is a valid, lexicographically
least sequence, and it is a bijection from `ℕ` onto the positive integers.
-/

namespace OMA.S_oeis_a329576

/-- The number of pairs `i < j < 6` with `c (n+i) + c (n+j)` prime. -/
def primeSums (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
    p.1 < p.2 ∧ (c (n + p.1.val) + c (n + p.2.val)).Prime).card

/-- Distinct positive terms, and exactly 7 prime pairwise sums in every window of 6 consecutive terms. -/
def Valid (c : ℕ → ℕ) : Prop :=
  (∀ n, 0 < c n) ∧ Function.Injective c ∧ ∀ n, primeSums c n = 7

/-- No valid sequence is lexicographically smaller than `c`. -/
def LexLeast (c : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Valid d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i

theorem main : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329576
