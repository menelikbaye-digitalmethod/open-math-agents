import Mathlib

/-!
# OEIS A369899: smallest unused number that is a substring of the sum of all previous terms

Source: https://oeis.org/A369899
Credit: Sudharsan Rajendiran

A369899 is defined by `a(1) = 1`, `a(2) = 2` and, for `n > 2`, `a(n)` is the smallest unused positive
number that is a substring of the sum of all previous terms (in decimal). Scott R. Shannon (Feb 2024)
conjectured that the sequence is a permutation of the positive integers; we state that conjecture.

Conventions: the decimal string of `x` is `(Nat.digits 10 x).reverse` (most significant digit first);
substring is `List.IsInfix`. The terms are built as a list, newest first, starting from `[2, 1]`;
`a 0` is a placeholder outside the offset, and the permutation claim is
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a369899

/-- The decimal digits of `x`, most significant first. -/
def dstr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- The next term given the earlier terms `l` (in any order). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ List.IsInfix (dstr m) (dstr l.sum)}

/-- `terms k` = `[a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A369899(n) for `n ≥ 1` (`a 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a369899
