import Mathlib

/-!
# OEIS A165204: Hankel transform of A165203

Source: https://oeis.org/A165204
Credit: Sudharsan Rajendiran

A165203 is the expansion of `(1 + x) c(x)^3 / (1 - x c(x)^3)`, where `c(x)` is the g.f. of the
Catalan numbers A000108, and A165204(n) is its Hankel transform: the determinant of the
`(n+1) × (n+1)` matrix `(b(i+j))_{0 ≤ i, j ≤ n}` with `b = A165203` (offset 0).
Colin Barker conjectured (Feb 2018) the g.f. `(1 - 8x + 2x^2 - x^3)/(1 - 3x + 8x^2 - 3x^3 + x^4)` and
the recurrence `a(n) = 3a(n-1) - 8a(n-2) + 3a(n-3) - a(n-4)` for `n > 3`. We state both, the g.f. as
an identity of formal power series over `ℚ` with the denominator multiplied across.

Conventions: everything is computed over `ℚ`; `1 - x c(x)^3` has constant coefficient `1`, so its
inverse in `ℚ⟦X⟧` is the usual one.
-/

namespace OMA.S_oeis_a165204

open PowerSeries

/-- The g.f. `c(x)` of the Catalan numbers. -/
noncomputable def catalanSeries : ℚ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℚ)

/-- The g.f. `(1 + x) c(x)^3 / (1 - x c(x)^3)` of A165203. -/
noncomputable def bSeries : ℚ⟦X⟧ :=
  (1 + X) * catalanSeries ^ 3 * (1 - X * catalanSeries ^ 3)⁻¹

/-- A165203(k), the `k`-th coefficient of `bSeries`. -/
noncomputable def b (k : ℕ) : ℚ := PowerSeries.coeff k bSeries

/-- A165204(n): the Hankel determinant `det (b(i+j))_{0 ≤ i, j ≤ n}`. -/
noncomputable def a (n : ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin (n + 1) => b ((i : ℕ) + j))

theorem main :
    PowerSeries.mk a * (1 - 3 * X + 8 * X ^ 2 - 3 * X ^ 3 + X ^ 4) =
        1 - 8 * X + 2 * X ^ 2 - X ^ 3 ∧
      ∀ n > 3, a n = 3 * a (n - 1) - 8 * a (n - 2) + 3 * a (n - 3) - a (n - 4) := by
  sorry

end OMA.S_oeis_a165204
