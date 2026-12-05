import Mathlib

/-! Source: https://mathoverflow.net/questions/376033 -/

namespace OMA.S_mo_376033

open Set

/-- The perspective of a function, evaluated at numerator one. -/
noncomputable def perspectiveDual (f : ℝ → ℝ) (t : ℝ) : ℝ := t * f t⁻¹

/-- Membership in the epigraph of the Fenchel conjugate with positive primal domain.
This formulation also covers conjugates taking the value positive infinity. -/
def conjugateEpigraph (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → u * x - f x ≤ v

/-- Perspective duality on the positive half-line transposes and negates the coordinates of the Fenchel-conjugate epigraph. -/
theorem main : ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f → f 1 = 0 →
  ConvexOn ℝ (Ioi 0) (perspectiveDual f) ∧ perspectiveDual f 1 = 0 ∧
  EqOn (perspectiveDual (perspectiveDual f)) f (Ioi 0) ∧
  ∀ u v : ℝ, conjugateEpigraph (perspectiveDual f) u v ↔ conjugateEpigraph f (-v) (-u) := by sorry

end OMA.S_mo_376033
