import Mathlib

/-!
# OEIS A376225: [x^(2n)] A(x)^(3n) = -3 and a closed form for [x^(2n+1)] A(x)^(3n+1)

Source: https://oeis.org/A376225
Credit: Sudharsan Rajendiran

A376225: the g.f. `A(x)` satisfies `[x^(2n)] A(x)^(3n) = -3` and
`[x^(2n+1)] A(x)^(3n+1) = [x^(2n+1)] A(x)^(3n+2)` for `n >= 1` (offset 0; data 1, 1, -2, 10, -43,
...). Paul D. Hanna conjectures the formula
`[x^(2n+1)] A(x)^(3n+1) = (3n+1) Product_{k=1..n} (3k+2)` for `n >= 1` (verified for the
initial 1001 terms). We state this conjecture.

Conventions: `A` is taken as a hypothesis: a power series over `ℚ` with `a(0) = 1` and `a(1) = 1`
(the first data terms) satisfying both conditions for all `n >= 1`. These determine `A` uniquely:
in the first condition `a(2n)` enters `[x^(2n)] A^(3n)` linearly with factor `3n`, and in the
second `a(2n+1)` enters the difference of the two sides linearly with factor `-1`; all other terms
involve only earlier coefficients.
-/

namespace OMA.S_oeis_a376225

theorem main : ∀ A : PowerSeries ℚ,
    PowerSeries.constantCoeff A = 1 → PowerSeries.coeff 1 A = 1 →
    (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff (2 * n) (A ^ (3 * n)) = -3) →
    (∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
        PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 2))) →
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
        (3 * (n : ℚ) + 1) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 2) := by
  sorry

end OMA.S_oeis_a376225
