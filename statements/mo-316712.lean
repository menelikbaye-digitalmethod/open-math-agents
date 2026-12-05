import Mathlib

/-! # A computation in Conrey's paper on Riemann zeta function
Source: https://mathoverflow.net/questions/316712

Evaluation of the displayed real integral and the precise condition for its vanishing.
-/
namespace OMA.S_mo_316712

theorem main : ∀ R l θ : ℝ,
  let B := θ * ∫ y in (0:ℝ)..1, Real.exp (2*R*y) * (R*(1+l*y)^2 + l*(1+l*y))
  B = θ * (Real.exp (2*R)*(1+l)^2 - 1)/2 ∧
    (B = 0 ↔ θ = 0 ∨ Real.exp (2*R)*(1+l)^2 = 1) := by sorry

end OMA.S_mo_316712
