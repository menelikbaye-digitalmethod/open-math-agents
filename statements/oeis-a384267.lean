import Mathlib

/-!
# A384267: Hanna's parity conjecture (C.1)

Source: https://oeis.org/A384267
Credit: @marcusbuffett

`a(n) = abs([x^n] 1 + x/A(x)^2)`, where `A(x) = Σ a(n) x^n` is the g.f.; equivalently
`A(x) = 1 + x * abs(1/A(x)^2)`, the absolute value taken coefficientwise. This determines `A`
uniquely among integer power series with constant term `1`, since the coefficient of `x^n` on
the right depends only on the coefficients of `A` below `x^n`.

Conjecture (C.1): `a(n) ≡ binomial(3n-1, n)/(3n-1) (mod 2)` (cf. A006013), for `n ≥ 1`.
-/

namespace OMA.S_oeis_a384267

open PowerSeries

/-- The coefficientwise absolute value of an integer power series. -/
noncomputable def absSeries (F : PowerSeries ℤ) : PowerSeries ℤ :=
  mk (fun n => |coeff n F|)

/-- `A` is the g.f. of A384267: `A(0) = 1` and `A = abs(1 + x/A^2)` coefficientwise. -/
def IsGF (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 1 ∧ A = absSeries (1 + X * invOfUnit (A ^ 2) 1)

theorem main : (∃ A : PowerSeries ℤ, IsGF A) ∧
    ∀ A : PowerSeries ℤ, IsGF A → ∀ n : ℕ, 1 ≤ n →
      coeff n A % 2 = ((Nat.choose (3 * n - 1) n / (3 * n - 1) : ℕ) : ℤ) % 2 := by
  sorry

end OMA.S_oeis_a384267
