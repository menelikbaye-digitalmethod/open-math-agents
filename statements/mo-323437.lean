import Mathlib

/-! # Global solution of second order ODE defined on Riemannian manifold

Source: https://mathoverflow.net/questions/323437

Counterexample on the Euclidean line, with constant potential. Its exponential at p is
v ↦ p + v, a global bijection. Even existence fails for any nonzero initial velocity.
The derivative at the initial time is taken from the right; the singular equation
is imposed only at strictly positive times.
-/
namespace OMA.S_mo_323437

theorem main : ∀ (p u : ℝ), u ≠ 0 → ¬ ∃ x : ℝ → ℝ,
    x 0 = p ∧ HasDerivWithinAt x u (Set.Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → DifferentiableAt ℝ x t ∧
      HasDerivAt (deriv x) (-(3 / t) * deriv x t) t := by sorry

end OMA.S_mo_323437
