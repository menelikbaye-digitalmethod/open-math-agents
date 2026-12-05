import Mathlib

/-!
The question asks for a rigid analytic proof of the functional equation of the Riemann zeta
function. This file states that functional equation in its symmetric form: the completed zeta
function Λ(s), which equals π^(−s/2) Γ(s/2) ζ(s) away from its poles, satisfies Λ(1 − s) = Λ(s).

Source: https://mathoverflow.net/questions/314630
-/

namespace OMA.S_mo_314630

/-- The functional equation of the completed Riemann zeta function. -/
theorem main : ∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s := by
  sorry

end OMA.S_mo_314630
