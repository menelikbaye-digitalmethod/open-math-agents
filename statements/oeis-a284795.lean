import Mathlib

/-!
# OEIS A284795: positions of 0 in the difference sequence of the fixed point of 0 -> 01, 1 -> 0011

Source: https://oeis.org/A284795 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, Apr 14 2017), offset 1: Positions of 0's in A284793.
A284793 (offset 1) is the difference sequence of A284775, and A284775 (offset 1) is the fixed
point of the morphism 0 -> 01, 1 -> 0011.
Comment: This sequence and A284795 and A284796 form a partition of the positive integers.
Conjecture: for n>=1, we have a(n)-3n+3 in {0,1}, 3*n+2-A284795(n) in {0,1,2,3}, and
3*n-2-A284795(n) in {0,1}.

Formalization notes:
* The comment is shared by the three sibling entries A284794, A284795, A284796 (the positions of
  -1, 0 and 1 in A284793). In A284794 it reads: 3n-a(n) in {0,1,2}, 3*n+2-A284795(n) in
  {0,1,2,3}, and 3*n-2-A284796(n) in {0,1}. The clause about this sequence is
  3*n+2-A284795(n) in {0,1,2,3}, and that is the conjecture stated here. The other two clauses
  concern A284794 and A284796 (read literally for A284795 they fail at n = 1, where a(1) = 3);
  the A284796 clause was proved by Michel Dekking (Nov 24 2019, in A284796).
* Words are lists of the digits 0 and 1, `iter k` is the k-th iterate of the morphism applied to
  the word 0 (each iterate extends the one before), and `A284775 i` (i >= 1) is the i-th letter of
  the fixed point, read off `iter i`, which has more than i letters.
* `A284793 i` (i >= 1) is A284775(i + 1) - A284775(i), an integer.
* `a n` is the n-th (n >= 1) position i >= 1 with A284793(i) = 0, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1. The first terms are
  a(1..10) = 3, 5, 11, 13, 15, 17, 21, 23, 27, 29, the entry's data.
* `main` states the conjecture in the integers: 3n + 2 - a(n) is one of 0, 1, 2, 3 for every
  n >= 1.
-/

namespace OMA.S_oeis_a284795

/-- The morphism 0 -> 01, 1 -> 0011 (only the letters 0 and 1 occur). -/
def sigma : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [0, 0, 1, 1]

/-- The k-th iterate of the morphism applied to the word 0. -/
def iter (k : ℕ) : List ℕ := (fun w : List ℕ => w.flatMap sigma)^[k] [0]

/-- A284775(i) for i >= 1: the i-th letter of the fixed point, read off `iter i`. -/
def A284775 (i : ℕ) : ℕ := (iter i).getD (i - 1) 0

/-- A284793(i) for i >= 1: the difference A284775(i + 1) - A284775(i). -/
def A284793 (i : ℕ) : ℤ := (A284775 (i + 1) : ℤ) - A284775 i

/-- A284795(n) for n >= 1: the position of the n-th 0 in A284793. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A284793 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (3 * n + 2 : ℤ) - a n ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  sorry

end OMA.S_oeis_a284795
