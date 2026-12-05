import Mathlib

/-!
# OEIS A329563: exactly five prime pairwise sums among any 5 consecutive terms

Source: https://oeis.org/A329563
Credit: Sudharsan Rajendiran

A329563 is the lexicographically earliest sequence of distinct positive integers such that for all
`n ≥ 1` exactly five of the 10 sums `a(n+i) + a(n+j)`, `0 ≤ i < j < 5`, are prime (counted with
multiplicity). It begins 1, 2, 3, 4, 5, 8, 9, 14, 6, 23, 17, 7, 12, 24, 10, ... The OEIS entry states the conjecture that it is a permutation of
the positive integers.

Conventions: a candidate sequence is `c : ℕ → ℕ` with `c k = a(k+1)` (0-indexed). `Valid c` says
all terms are positive, pairwise distinct, and every window `c n, ..., c (n+4)` has exactly 5 prime
pairwise sums. `LexLeast c` says no valid sequence is lexicographically smaller. A lexicographically
least valid sequence is unique, so the conjecture is stated as: there is a valid, lexicographically
least sequence, and it is a bijection from `ℕ` onto the positive integers.
-/

namespace OMA.S_oeis_a329563

/-- The number of pairs `i < j < 5` with `c (n+i) + c (n+j)` prime. -/
def primeSums (c : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
    p.1 < p.2 ∧ (c (n + p.1.val) + c (n + p.2.val)).Prime).card

/-- Distinct positive terms, and exactly 5 prime pairwise sums in every window of 5 consecutive terms. -/
def Valid (c : ℕ → ℕ) : Prop :=
  (∀ n, 0 < c n) ∧ Function.Injective c ∧ ∀ n, primeSums c n = 5

/-- No valid sequence is lexicographically smaller than `c`. -/
def LexLeast (c : ℕ → ℕ) : Prop :=
  ∀ d : ℕ → ℕ, Valid d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i

theorem main : ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c ∧ Set.BijOn c Set.univ {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329563
