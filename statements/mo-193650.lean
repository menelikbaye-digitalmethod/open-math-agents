import Mathlib
/-! # A vector space associated with a vector field on a symplectic manifold
https://mathoverflow.net/questions/193650

Lie-closure question, tested on the standard symplectic four-space.
-/
namespace OMA.S_mo_193650
open scoped ContDiff
abbrev E := Fin 4 → ℝ
noncomputable def omega (u v : E) : ℝ :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2
noncomputable def divergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap
def InS (X Y : E → E) : Prop := ContDiff ℝ ∞ Y ∧ ∀ x,
  fderiv ℝ (fun p => omega (X p) (Y p)) x (X x) = (1 / 2 : ℝ) * divergence X x * omega (X x) (Y x)
theorem main : ∀ X : E → E, ContDiff ℝ ∞ X → ∀ Y Z : E → E,
  InS X Y → InS X Z → InS X (VectorField.lieBracket ℝ Y Z) := by sorry
end OMA.S_mo_193650
