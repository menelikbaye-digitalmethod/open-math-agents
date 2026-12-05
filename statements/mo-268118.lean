import Mathlib

/-!
# Deriving a generalized Bessel equation by change of variables

Source: https://mathoverflow.net/questions/268118

The question asks how its generalized equation (5) is obtained. Set
`α = (1 - a) / 2`, let `z = x^q`, and set
`y(x) = x^α exp(-b x^p / p) f(z)`. Equation (5) for `y` is equivalent to
the rescaled Bessel equation `z² f'' + z f' + ((d z² + c - α²) / q²) f = 0`.
For nonzero `d`, rescaling `z` by a square root of `d / q²` gives the
usual Bessel equation. The parameters `a = -3`, `b = 2`, `p = 4`,
`c = 3`, `d = -5`, and `q = 1` give the proposed exponential factor
and the modified Bessel equation of order one after rescaling by `√5`.
They give `x(4x⁴ - 3)` as the first-derivative coefficient, while
equation (1) as printed has `x(4x³ - 3)`.

Formalization notes:
* All variables and parameters are complex. Powers with complex exponents
  use the principal branch on `Complex.slitPlane`.
* The substitution is local at the evaluation point. The two derivatives
  of `f` exist locally by `ContDiffAt ℂ 2`. Nonzero `p` and `q` are
  required by the substitution and the transformed equation.
* The equivalence derives equation (5) for all its coefficients. It
  addresses the derivation question, with the Bessel equation kept in
  rescaled form so that the formula also covers the degenerate case `d = 0`.
-/

namespace OMA.S_mo_268118

theorem main : ∀ (a b c d p q x : ℂ) (f : ℂ → ℂ),
    p ≠ 0 → q ≠ 0 → x ∈ Complex.slitPlane → ContDiffAt ℂ 2 f (x ^ q) →
    let α := (1 - a) / 2
    let y : ℂ → ℂ := fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)
    let z := x ^ q
    x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
        (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
      z ^ 2 * deriv (deriv f) z + z * deriv f z + ((d * z ^ 2 + c - α ^ 2) / q ^ 2) * f z = 0 := by
  sorry

end OMA.S_mo_268118
