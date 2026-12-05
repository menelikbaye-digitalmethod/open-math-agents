import Mathlib

/-!
# OEIS A319940: parity of the series with [x^n] exp(-n A(x)) / (1 - n x)^n = 0

Source: https://oeis.org/A319940
Credit: Sudharsan Rajendiran

A319940 (offset 1) is the coefficient sequence of the o.g.f. `A(x) = x + 3x^2 + 30x^3 + ...` satisfying
`[x^n] exp(-n A(x)) / (1 - n x)^n = 0` for all `n > 0`. Paul D. Hanna (Oct 2018) conjectured that
`a(n)` is even for `n > 2`, and that `a(2^k + 1) ≡ 2 (mod 4)` for `k ≥ 1`. We state both parts.

Conventions: `A` is a power series over `ℚ` with zero constant term (the offset is 1). The condition
for `n` determines `a(n)` uniquely from `a(1), ..., a(n-1)` (the coefficient of `x^n` equals `-n a(n)`
plus terms in earlier coefficients), so we quantify over every such `A`. `exp(-n A(x))` is
`PowerSeries.subst (-n A) (PowerSeries.exp ℚ)` and `1/(1 - n x)^n` is the inverse power series.
That the terms are integers is part of the claim (stated as `a(n) = 2z` and `a(2^k+1) = 4z + 2` with
`z : ℤ`), as the OEIS entry only observes integrality without proof.
-/

namespace OMA.S_oeis_a319940

/-- `A` satisfies the defining property of A319940: zero constant term and
`[x^n] exp(-n A(x)) / (1 - n x)^n = 0` for every `n > 0`. -/
def IsSol (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧
    ∀ n : ℕ, 0 < n →
      PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.C (-(n : ℚ)) * A) (PowerSeries.exp ℚ) *
          ((1 - PowerSeries.C (n : ℚ) * PowerSeries.X) ^ n)⁻¹) = 0

theorem main : ∀ A : PowerSeries ℚ, IsSol A →
    (∀ n : ℕ, 2 < n → ∃ z : ℤ, PowerSeries.coeff n A = 2 * (z : ℚ)) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ z : ℤ, PowerSeries.coeff (2 ^ k + 1) A = 4 * (z : ℚ) + 2) := by
  sorry

end OMA.S_oeis_a319940
