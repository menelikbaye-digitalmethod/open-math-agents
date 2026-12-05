import Mathlib

/-!
# A324252: the positive integers properly represented by x^2 - 2*y^2

Source: https://oeis.org/A324252 (Wolfdieter Lang, Triangle T(n, k) read by rows from upwards
antidiagonals of array A, where A(n, k) is the number of families (also called classes) of proper
solutions of the Pell equation x^2 - D(n)*y^2 = k, for k >= 1; comment marked conjecture)

> The positions of the nonzero entries in row n give the list of the k values for which proper
> solutions exist. These position lists are A057126 (conjecture) and A243655, for k = 1 and 2.

What is stated: the part marked as a conjecture, namely row n = 1 of the array A, where
D(1) = A000037(1) = 2. By the first sentence of the quote, the positions of the nonzero entries of
row 1 are the k >= 1 for which x^2 - 2*y^2 = k has a proper solution, and A057126 is the list of
numbers k such that 2 is a square mod k. So the conjecture is: for every integer k >= 1, the Pell
equation x^2 - 2*y^2 = k has a solution in integers with gcd(x, y) = 1 if and only if 2 is a
square modulo k. Row n = 2 (D = 3, the list A243655, not marked as a conjecture) is not stated here.

Conventions: k is a natural number with 0 < k; a proper solution is a pair of integers (x, y) with
`Int.gcd x y = 1` (only x^2 and y^2 occur, so allowing signs is the same as asking for a
nonnegative proper solution); 2 is a square mod k is `IsSquare (2 : ZMod k)`, the PARI test
issquare(Mod(2, k)) of A057126 (for k = 1 every residue is a square, and A057126 starts with 1).
-/

namespace OMA.S_oeis_a324252

theorem main : ∀ k : ℕ, 0 < k →
    ((∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 - 2 * y ^ 2 = (k : ℤ)) ↔ IsSquare (2 : ZMod k)) := by
  sorry

end OMA.S_oeis_a324252
