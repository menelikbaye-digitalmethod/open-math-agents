import Mathlib

namespace OMA.S_mo_412635

/-- https://mathoverflow.net/questions/412635
In the one-dimensional case v=0 and ω=ℝ, the controlled ODE reaches any
point in unit time, but the PDE as written has ∂ₜρ=0 because the control
u(t) has zero spatial derivative. Hence point controllability does not
imply density controllability in this special case. The result concerns
classical solutions and the displayed additive control, not a modified
multiplicative transport control. -/
theorem main :
    (∀ x y : ℝ, ∃ path : ℝ → ℝ, path 0 = x ∧ path 1 = y ∧
      ∀ t, HasDerivAt path (y-x) t) ∧
    (∀ ρ : ℝ → ℝ → ℝ,
      (∀ x t, HasDerivAt (fun s => ρ s x) 0 t) → ∀ x, ρ 1 x = ρ 0 x) := by
  sorry

end OMA.S_mo_412635