import Mathlib

/-!
# Maximal and second max of chi-squared (normal squared) distribution

Source: https://mathoverflow.net/questions/251511
Credit: @zarnab222-dev

The source considers i.i.d. variables log chi^2 with chi ~ N(0,1) and states their distribution function:
F(x) = P(log chi^2 <= x) = 2 Phi(e^(x/2)) - 1, with Phi the standard normal distribution function.
This states that identity for every real x. The variable chi is realized as the identity on the real line
under the standard Gaussian law gaussianReal 0 1, P is that law (as a real number, via Measure.real), and
Phi is its cumulative distribution function. Lean sets log 0 = 0; the point chi = 0 has probability zero.
-/

namespace OMA.S_mo_251511

open MeasureTheory ProbabilityTheory

theorem main : ∀ x : ℝ,
    (gaussianReal 0 1).real {z : ℝ | Real.log (z ^ 2) ≤ x} =
      2 * cdf (gaussianReal 0 1) (Real.exp (x / 2)) - 1 := by
  sorry

end OMA.S_mo_251511
