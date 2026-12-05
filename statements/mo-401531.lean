import Mathlib

/-! Searching for a type of geometric flow in Lorentzian geometry.
Source: https://mathoverflow.net/questions/401531 -/

namespace OMA.S_mo_401531

open scoped ENNReal

abbrev Event := Fin 3 → ℝ
abbrev Lorentz (u v : Event) : ℝ := -u 0 * v 0 + u 1 * v 1 + u 2 * v 2
abbrev Initial (p : Fin 2 → ℝ) : Event := ![p 0, p 1, 0]

/-- The literal supremum in the question, in flat globally hyperbolic
Minkowski spacetime. The second form is computed by contracting the
ambient Hessian of a parametrization with its spacelike unit normal.
No unit-length restriction is put on the tangent vector. -/
noncomputable def curvature (F : (Fin 2 → ℝ) → Event)
    (normal : (Fin 2 → ℝ) → Event) : ℝ≥0∞ :=
  ⨆ (p : Fin 2 → ℝ) (v : Fin 2 → ℝ), ENNReal.ofReal
    |Lorentz (normal p) (fderiv ℝ (fderiv ℝ F) p v v)|

/-- Even in Minkowski space, the timelike coordinate plane cannot be the
initial leaf of the requested family. We allow arbitrary candidate leaves
and normals, so neither smooth foliation nor the condition at infinity can
repair the strict-decrease obstruction. -/
theorem main : ¬ ∃ (F : ℝ → (Fin 2 → ℝ) → Event)
    (normal : ℝ → (Fin 2 → ℝ) → Event),
    F 0 = Initial ∧ (∀ t > 0, curvature (F t) (normal t) < curvature (F 0) (normal 0)) := by
  sorry

end OMA.S_mo_401531
