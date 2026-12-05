import Mathlib

/-!
# Polynomials with some roots whose product is 1

Source: https://mathoverflow.net/questions/229254
Credit: @zarnab222-dev

The source considers x^n - (a_1 + C(n,1)) x^(n-1) + ... + (-1)^(n-1) (a_(n-1) + C(n,n-1)) x + (-1)^n
and the polynomial P(a_1, ..., a_(n-1)) that must vanish when k of the roots have product 1. For
k = 2, n = 5 it writes the factorization (x^3+px^2+qx-1)(x^2+rx+1) and asserts that P is, up to a
constant multiple, the displayed cubic P5 (which has no linear term); for k = 3, n = 6 it asserts
that P is the displayed cubic P6.
This states that these displayed polynomials vanish on the respective loci: whenever the degree 5
polynomial factors as (x^3+px^2+qx-1)(x^2+rx+1) (two roots with product 1), P5(a_1,...,a_4) = 0, and
whenever the degree 6 polynomial factors as (x^3+px^2+qx-1)(x^3+rx^2+sx-1) (three roots with
product 1), P6(a_1,...,a_5) = 0. All quantities are complex numbers.
-/

namespace OMA.S_mo_229254

/-- The polynomial displayed for k = 2, n = 5. -/
def P5 (a1 a2 a3 a4 : ℂ) : ℂ :=
  -a1 ^ 3 + a3 * a1 ^ 2 + a4 * a1 ^ 2 + a1 ^ 2 + a4 ^ 2 * a1 - 2 * a2 * a1 + 2 * a3 * a1
    - a2 * a4 * a1 - a3 * a4 * a1 - 2 * a4 * a1 - a4 ^ 3 + a2 ^ 2 + a3 ^ 2 + a2 * a4 ^ 2 + a4 ^ 2
    - 2 * a2 * a3 + 2 * a2 * a4 - 2 * a3 * a4

/-- The polynomial displayed for k = 3, n = 6. -/
def P6 (a1 a2 a3 a4 a5 : ℂ) : ℂ :=
  a1 ^ 3 - a4 * a1 ^ 2 + 3 * a1 ^ 2 - 4 * a2 * a1 + 6 * a3 * a1 - 12 * a4 * a1 + a3 * a5 * a1
    + 22 * a5 * a1 + a5 ^ 3 - a3 ^ 2 - a2 * a5 ^ 2 + 3 * a5 ^ 2 + 4 * a2 * a4 - 12 * a2 * a5
    + 6 * a3 * a5 - 4 * a4 * a5

theorem main :
    (∀ a1 a2 a3 a4 p q r : ℂ,
      (∀ x : ℂ, x ^ 5 - (a1 + 5) * x ^ 4 + (a2 + 10) * x ^ 3 - (a3 + 10) * x ^ 2 + (a4 + 5) * x - 1 =
        (x ^ 3 + p * x ^ 2 + q * x - 1) * (x ^ 2 + r * x + 1)) →
      P5 a1 a2 a3 a4 = 0) ∧
    (∀ a1 a2 a3 a4 a5 p q r s : ℂ,
      (∀ x : ℂ, x ^ 6 - (a1 + 6) * x ^ 5 + (a2 + 15) * x ^ 4 - (a3 + 20) * x ^ 3
          + (a4 + 15) * x ^ 2 - (a5 + 6) * x + 1 =
        (x ^ 3 + p * x ^ 2 + q * x - 1) * (x ^ 3 + r * x ^ 2 + s * x - 1)) →
      P6 a1 a2 a3 a4 a5 = 0) := by
  sorry

end OMA.S_mo_229254
