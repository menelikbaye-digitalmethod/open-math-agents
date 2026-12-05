import Mathlib

/-!
# OEIS A206000: inverse Euler transform of `2 - A195981`

Source: https://oeis.org/A206000
Credit: @stoyanov-x

A195980 is the leading-root series `xi_0(y) = 1 + y + 2y^2 + ...` of the partial
theta function. A195981 is the coefficient series of `1 / xi_0(y)`. A206000 is the
inverse Euler transform of `2 - A195981`. The entry conjectures that its terms are
nonnegative and convex.

The statement below is made for any pair of formal power series satisfying these
defining properties. Nonnegativity is stated pointwise. Convexity is stated as
nonnegativity of every second forward difference.

The conventions agree with the already formalized companion A205999. They were
checked against the initial A206000 terms
`1, 0, 0, 1, 2, 6, 15, 40, 110, 303, ...`.
-/

namespace OMA.S_oeis_a206000

/-- `A` is the leading root of the partial theta function, the defining coefficient
identity for A195980: every coefficient of
`Sum_{n>=0} (-1)^n y^(n(n-1)/2) A(y)^n` vanishes. -/
def IsLeadingRoot (A : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, ∑ n ∈ Finset.range (m + 2),
    (if n * (n - 1) / 2 ≤ m then
      (-1 : ℚ) ^ n * PowerSeries.coeff (m - n * (n - 1) / 2) (A ^ n) else 0) = 0

/-- `a` is the inverse Euler transform of `B`, expressed by the equivalent
logarithmic-derivative identity. -/
def IsInvEuler (B : PowerSeries ℚ) (a : ℕ → ℚ) : Prop :=
  PowerSeries.constantCoeff B = 1 ∧
    PowerSeries.X * PowerSeries.derivative ℚ B =
      B * PowerSeries.mk (fun n => ∑ d ∈ n.divisors, (d : ℚ) * a (d - 1))

theorem main :
    ∀ (A B : PowerSeries ℚ) (a : ℕ → ℚ), IsLeadingRoot A →
      B = 2 - PowerSeries.invOfUnit A 1 → IsInvEuler B a →
      (∀ n : ℕ, 0 ≤ a n) ∧
        (∀ n : ℕ, a n + a (n + 2) ≥ 2 * a (n + 1)) := by
  sorry

end OMA.S_oeis_a206000
