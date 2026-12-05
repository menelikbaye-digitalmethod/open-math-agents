import Mathlib

/-! # A symplectic version of critical points
Source: https://mathoverflow.net/questions/154650

The standard coordinate embedding of the unit 3-sphere into symplectic `ℝ⁶`
has no Lagrangian tangent plane, stated using the equation for the tangent
hyperplane of the unit sphere and the differential of the coordinate inclusion.
-/
namespace OMA.S_mo_154650

def lift (v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![v 0, v 1, v 2, v 3, 0, 0]

def tangent (p v : Fin 4 → ℝ) : Prop :=
  p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = 0

def omega (x y : Fin 6 → ℝ) : ℝ :=
  x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2 +
    x 4 * y 5 - x 5 * y 4

theorem main : ∀ p : Fin 4 → ℝ, (p 0)^2 + (p 1)^2 + (p 2)^2 + (p 3)^2 = 1 →
    ∃ u v : Fin 4 → ℝ, tangent p u ∧ tangent p v ∧ omega (lift u) (lift v) ≠ 0 := by sorry
end OMA.S_mo_154650
