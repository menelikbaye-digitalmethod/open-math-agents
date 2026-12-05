import Mathlib

/-!
# OEIS A079213: chains of black squares on a checkerboard

Source: https://oeis.org/A079213
Credit: Sudharsan Rajendiran

A079213 is the triangle read by rows (offset 0) giving `T(n, k)`, the number of sets of `k` black
squares in an `n X n` checkerboard with the upper left corner colored black, such that the line
joining any 2 squares slopes down to the right, `0 ≤ k ≤ n`. The OEIS entry conjectures the
bivariate generating function
`Sum_{n>=0, k>=0} T(n, k) x^n y^k = sqrt((1+x)/((1+x-x*y)((1-x)^2 - x*y*(1+x))))`.

Formalization conventions: squares are pairs `(i, j) : Fin n × Fin n` (row `i`, column `j`, with
`(0, 0)` the upper left corner); a square is black iff `i + j` is even. The line joining two
distinct squares slopes down to the right iff one of them has both a strictly larger row index and
a strictly larger column index than the other. The bivariate series is a power series in `x` whose
coefficients are polynomials in `y`. Since the series has constant term `1`, the square-root
identity is stated equivalently as `G^2 * D = 1 + x`, with the denominator `D` multiplied across.
-/

namespace OMA.S_oeis_a079213

/-- `T n k`: the number of `k`-element sets of black squares of the `n X n` checkerboard such that
any two of them are joined by a line sloping down to the right. -/
def T (n k : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n × Fin n)).powersetCard k).filter (fun s : Finset (Fin n × Fin n) =>
    (∀ p ∈ s, (p.1.val + p.2.val) % 2 = 0) ∧
      ∀ p ∈ s, ∀ q ∈ s, p = q ∨ (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2))).card

/-- The bivariate generating function `Sum_{n, k} T(n, k) x^n y^k`, as a power series in `x` with
coefficients in `ℚ[y]`. -/
noncomputable def G : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), (T n k : Polynomial ℚ) * Polynomial.X ^ k

/-- The variable `y`, as a constant power series in `x`. -/
noncomputable def y : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X

open PowerSeries in
theorem main :
    G ^ 2 * ((1 + X - X * y) * ((1 - X) ^ 2 - X * y * (1 + X))) = 1 + X := by
  sorry

end OMA.S_oeis_a079213
