import Mathlib

/-!
For the one-dimensional resolvent with zero drift, discount r=2 and step
forcing f(x)=2·1_{x>0}, the two displayed exponential pieces solve the
corresponding ODEs. Their values and first derivatives match at zero, while
their second derivatives differ. This records the smoothness obstruction
at the ODE level; it does not identify the stochastic expectation.

Source: https://mathoverflow.net/questions/237986
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237986

noncomputable def L (x : ℝ) : ℝ := Real.exp (2*x)/2
noncomputable def R (x : ℝ) : ℝ := 1-Real.exp (-2*x)/2

theorem main : ∀ x : ℝ,
    2*L x - deriv (deriv L) x / 2 = 0 ∧
    2*R x - deriv (deriv R) x / 2 = 2 ∧
    L 0 = R 0 ∧ deriv L 0 = deriv R 0 ∧
    deriv (deriv L) 0 = 2 ∧ deriv (deriv R) 0 = -2 := by sorry

end OMA.S_mo_237986