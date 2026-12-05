import Mathlib

/-!
# MathOverflow 336554, Question 2

Source: https://mathoverflow.net/questions/336554

The second question asks for the asymptotics of the integral of ali(x) / x^3
from 1 to X as X tends to infinity, where ali is the inverse of the
logarithmic integral. The integral converges, and the difference between its
limit and the truncated integral is asymptotic to log X / X.

The logarithmic integral on (1, infinity) is normalized by the usual
Cauchy principal value from 0. At 2, subtracting the pole 1 / (t - 1)
gives the ordinary integral below, since that pole has principal value
zero on (0, 2). The inverse uses the branch above 1. The limit integral
is taken over the ray with Lebesgue measure, and a quotient tending to
one expresses the leading term of the difference.

MathOverflow status: no posted answer to the second question.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_336554

open Filter MeasureTheory Set
open scoped Topology

/-- The logarithmic integral on the branch above 1. -/
noncomputable def li (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2, (Real.log t)⁻¹ - (t - 1)⁻¹) +
    ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Inverse of the increasing branch of the logarithmic integral. -/
noncomputable def ali : ℝ → ℝ := Function.invFunOn li (Ioi 1)

/-- The integrand in the question. -/
noncomputable def integrand (x : ℝ) : ℝ := ali x / x ^ 3

theorem main :
    IntegrableOn integrand (Ioi 1) ∧
      Tendsto (fun X => ((∫ x in Ioi 1, integrand x) - ∫ x in (1 : ℝ)..X, integrand x) /
        (Real.log X / X)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_336554
