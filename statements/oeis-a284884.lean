import Mathlib

/-!
# OEIS A284884: positions of 1 in the difference sequence of the fixed point of 0 -> 01, 1 -> 0110

Source: https://oeis.org/A284884 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, Apr 16 2017), offset 1: Positions of 1's in A284881.
A284881 (offset 1) is the difference sequence of A284878, and A284878 (offset 1) is the fixed
point of the morphism 0 -> 01, 1 -> 0110.
Comment: This sequence and A284882 and A284883 form a partition of the positive integers.
Conjecture: for n>=1, we have a(n)-3n-3 in {0,1,2}, 3*n+1-A284883(n) in {0,1,2,3}, and
3*n-1-A284884(n) in {0,1,2}.

Formalization notes:
* The comment is shared by the three sibling entries A284882, A284883, A284884 (the positions of
  -1, 0 and 1 in A284881). In A284882 it reads: 3n-a(n) in {0,1}, 3*n+1-A284883(n) in
  {0,1,2,3}, and 3*n-1-A284884(n) in {0,1,2}. The clause about this sequence is
  3*n-1-A284884(n) in {0,1,2}, and that is the conjecture stated here. The other two clauses
  concern A284882 and A284883 (read literally for A284884 the first one fails at n = 1, where
  a(1) = 1).
* Words are lists of the digits 0 and 1, `iter k` is the k-th iterate of the morphism applied to
  the word 0 (each iterate extends the one before), and `A284878 i` (i >= 1) is the i-th letter of
  the fixed point, read off `iter i`, which has more than i letters.
* `A284881 i` (i >= 1) is A284878(i + 1) - A284878(i), an integer.
* `a n` is the n-th (n >= 1) position i >= 1 with A284881(i) = 1, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..10) = 1, 3, 7, 9, 13, 17, 19, 21, 25, 27, the entry's data.
* `main` states the conjecture in the integers: 3n - 1 - a(n) is one of 0, 1, 2 for every n >= 1.
-/

namespace OMA.S_oeis_a284884

/-- The morphism 0 -> 01, 1 -> 0110 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0, 1, 1, 0]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A284878(i) for i >= 1: the i-th letter of the fixed point, read off `iter i`. -/
def A284878 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A284881(i) for i >= 1: the difference A284878(i + 1) - A284878(i). -/
def A284881 (i : ℕ) : ℤ := (A284878 (i + 1) : ℤ) - A284878 i

/-- A284884(n) for n >= 1: the position of the n-th 1 in A284881. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284881 i = 1) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (3 * n - 1 : ℤ) - a n ∈ ({0, 1, 2} : Finset ℤ) := by
  sorry

end OMA.S_oeis_a284884
