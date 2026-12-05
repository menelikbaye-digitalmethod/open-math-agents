import Mathlib

/-!
# OEIS A267297: square triangular numbers that are sums of two nonzero nonconsecutive triangular numbers

Source: https://oeis.org/A267297
Credit: Sudharsan Rajendiran

A267297 (offset 1) lists the square triangular numbers (terms of A001110) that are the sum of two
nonzero nonconsecutive triangular numbers. The entry records three conjectures:
1. except for the terms `0, 1, 36, 48024900`, the sequence is identical to A001110;
2. (Colin Barker, Mar 2016) `a(n) = 35 a(n-1) - 35 a(n-2) + a(n-3)` for `n > 6`;
3. (Colin Barker, Mar 2016) the g.f. is
   `x (1225 - 1259x + 36x^2 + 1583407981x^3 - 1630019160x^4 + 46611179x^5) / ((1-x)(1-34x+x^2))`.
We state all three as a conjunction: (1) as a characterization of membership, (2) over `ℤ`, and
(3) as an identity of formal power series over `ℚ` with the denominator multiplied across, using
`0` as the coefficient of `x^0` (the sequence starts at offset 1, matching the factor `x`).

Conventions: `T i = i (i+1)/2`; the two triangular numbers are `T i` and `T j` with `i, j ≥ 1`
(nonzero) and `i, j` not consecutive integers (`i + 1 ≠ j` and `j + 1 ≠ i`; `i = j` is allowed,
which does not change any term of A001110 checked). A square triangular number is a natural number
that is a perfect square and equal to some `T k` (so `0` and `1` are included, as in A001110).
`a n = Nat.nth P (n - 1)` is the `n`-th term in increasing order.
-/

namespace OMA.S_oeis_a267297

/-- The `i`-th triangular number. -/
def T (i : ℕ) : ℕ := i * (i + 1) / 2

/-- `N` is a square triangular number (a term of A001110). -/
def sqTri (N : ℕ) : Prop := IsSquare N ∧ ∃ k, T k = N

/-- `N` is a square triangular number that is a sum of two nonzero nonconsecutive triangular
numbers. -/
def P (N : ℕ) : Prop :=
  sqTri N ∧ ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i ∧ T i + T j = N

/-- A267297(n) (offset 1): the `n`-th term of the sequence, in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

open PowerSeries in
theorem main :
    (∀ N, P N ↔ sqTri N ∧ N ∉ ({0, 1, 36, 48024900} : Finset ℕ)) ∧
    (∀ n, 6 < n → (a n : ℤ) = 35 * a (n - 1) - 35 * a (n - 2) + a (n - 3)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) * (1 - 34 * X + X ^ 2)) =
      X * (1225 - 1259 * X + 36 * X ^ 2 + 1583407981 * X ^ 3 - 1630019160 * X ^ 4 +
        46611179 * X ^ 5) := by
  sorry

end OMA.S_oeis_a267297
