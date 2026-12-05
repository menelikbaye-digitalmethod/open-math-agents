import Mathlib

/-! # The Monge–Ampère equation with a non positive right hand side

Source: https://mathoverflow.net/questions/346150

We ask for universal pointwise classical solvability in dimension one, a necessary
case of unrestricted solvability. Here the Hessian determinant is the second
derivative. Derivatives are only required to exist on the open domain.
-/
namespace OMA.S_mo_346150

theorem main : ∀ (Ω : Set ℝ), IsOpen Ω → IsConnected Ω → ∀ f : ℝ → ℝ,
    ∃ u : ℝ → ℝ, ∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ HasDerivAt (deriv u) (f x) x := by sorry

end OMA.S_mo_346150
