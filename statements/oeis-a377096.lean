import Mathlib

/-!
# OEIS A377096: [x^(2n)] A(x)^(5n) = -5 and a closed form for [x^(2n+1)] A(x)^(5n+2)

Source: https://oeis.org/A377096
Credit: Sudharsan Rajendiran

A377096: the g.f. `A(x)` satisfies `[x^(2n)] A(x)^(5n) = -5` and
`[x^(2n+1)] A(x)^(5n+2) = [x^(2n+1)] A(x)^(5n+3)` for `n >= 1` (offset 0; data 1, 1, -3, 21, -143,
...). Paul D. Hanna conjectures the formula
`[x^(2n+1)] A(x)^(5n+2) = (5n+2) Product_{k=1..n} (5k+3)` for `n >= 1` (verified for the
initial 1001 terms). We state this conjecture.

Conventions: `A` is taken as a hypothesis: a power series over `ℚ` with `a(0) = 1` and `a(1) = 1`
(the first data terms) satisfying both conditions for all `n >= 1`. These determine `A` uniquely:
in the first condition `a(2n)` enters `[x^(2n)] A^(5n)` linearly with factor `5n`, and in the
second `a(2n+1)` enters the difference of the two sides linearly with factor `-1`; all other terms
involve only earlier coefficients.
-/

namespace OMA.S_oeis_a377096

theorem main : ∀ A : PowerSeries ℚ,
    PowerSeries.constantCoeff A = 1 → PowerSeries.coeff 1 A = 1 →
    (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff (2 * n) (A ^ (5 * n)) = -5) →
    (∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        PowerSeries.coeff (2 * n + 1) (A ^ (5 * n + 3))) →
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        (5 * (n : ℚ) + 2) * ∏ k ∈ Finset.Icc 1 n, (5 * (k : ℚ) + 3) := by
  sorry

end OMA.S_oeis_a377096
