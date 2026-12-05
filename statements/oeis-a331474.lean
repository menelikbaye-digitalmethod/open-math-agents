import Mathlib

/-!
# OEIS A331474: Hankel transform of A331473

Source: https://oeis.org/A331474
Credit: Sudharsan Rajendiran

A331474(n) is the Hankel transform of A331473, where A331473(k) is the alternating sum of
`(j+1) * Catalan(j+1)`, i.e. `A331473(k) = Sum_{j=0..k} (-1)^(k-j) * binomial(2j+2, j)`. The OEIS entry
conjectures the g.f. `(1 + 3x + 16x^2 - 8x^3 + 36x^4 - 12x^5 + x^6 - x^7)/(1 + 7x^2 + x^4)^2`.
We state it as an identity of formal power series over `ℚ` with the denominator multiplied across.

Conventions: A331473 is defined by the binomial sum above (one of its OEIS formulas, equal to the
alternating sum of `(j+1) * A000108(j+1) = A001791(j+1) = binomial(2j+2, j)`). The Hankel transform is
`a(n) = det (A331473(i+j))_{0 ≤ i, j ≤ n}` (offset 0, `a(0) = 1`).
-/

namespace OMA.S_oeis_a331474

/-- A331473(k) = Sum_{j=0..k} (-1)^(k-j) * binomial(2j+2, j). -/
def b (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k + 1), (-1) ^ (k - j) * ((2 * j + 2).choose j : ℤ)

/-- A331474(n): the determinant of the `(n+1) × (n+1)` Hankel matrix `(b (i+j))`. -/
def a (n : ℕ) : ℤ := Matrix.det (Matrix.of fun i j : Fin (n + 1) => b ((i : ℕ) + (j : ℕ)))

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 + 7 * X ^ 2 + X ^ 4) ^ 2 =
      1 + 3 * X + 16 * X ^ 2 - 8 * X ^ 3 + 36 * X ^ 4 - 12 * X ^ 5 + X ^ 6 - X ^ 7 := by
  sorry

end OMA.S_oeis_a331474
