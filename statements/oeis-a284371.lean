import Mathlib

/-!
# OEIS A284371: the n-th 1 of the fixed point of 0 -> 1, 1 -> 1001 stays near n * sqrt(3)

Source: https://oeis.org/A284371 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, Mar 26 2017), offset 1: Positions of 1 in A284369; complement of A284370.
Comment: Conjecture:  -2 < n*sqrt(3) < 3 for n >= 1.
A284369 is the fixed point of the morphism 0 -> 1, 1 -> 1001.

Formalization notes:
* As printed, the comment has lost the term a(n): read literally it says n*sqrt(3) < 3, which
  already fails at n = 2. The intended conjecture is -2 < n*sqrt(3) - a(n) < 3, the companion of
  the conjecture -3 < n*r - a(n) < 4 of A284370 (r = (3+sqrt(3))/2, and 1/r + 1/sqrt(3) = 1).
  The entry A284369 states the two together: with r as above and s = sqrt(3), so that
  1/r + 1/s = 1, Conjecture: -3 < n*r - u(n) < 4 and -2 < n*s - v(n) < 3 for n >= 1, where u and v
  are the positions of the 0s and of the 1s. This intended form is the one stated here.
* Words, `sigma`, `iter` and `A284369` are exactly as in the merged statement
  statements/oeis-a284370.lean (copied, since statements do not import each other): words are
  lists of the digits 0 and 1, `iter k` is the k-th iterate of the morphism applied to the word 1
  (each iterate extends the one before), and `A284369 i` (i >= 1) is the i-th letter of the fixed
  point, read off `iter i`, which has more than i letters.
* `a n` is the n-th (n >= 1) position i >= 1 with A284369(i) = 1, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..8) = 1, 4, 5, 6, 7, 10, 11, 14, the entry's data.
* `main` states both strict inequalities in the reals, with `Real.sqrt`, for every n >= 1.
-/

namespace OMA.S_oeis_a284371

/-- The morphism 0 -> 1, 1 -> 1001 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [1]
  | _ => [1, 0, 0, 1]

/-- The k-th iterate of the morphism applied to the word 1. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [1]

/-- A284369(i) for i >= 1: the i-th letter of the fixed point, read off `iter i`. -/
def A284369 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A284371(n) for n >= 1: the position of the n-th 1 in A284369. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284369 i = 1) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    -2 < (n : ℝ) * Real.sqrt 3 - a n ∧ (n : ℝ) * Real.sqrt 3 - a n < 3 := by
  sorry

end OMA.S_oeis_a284371
