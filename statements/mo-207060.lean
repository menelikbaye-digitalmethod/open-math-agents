import Mathlib

namespace OMA.S_mo_207060

/-- https://mathoverflow.net/questions/207060
For an instantaneous rigid velocity field v+ω×x, if two distinct contact
points have zero velocity, ω is linearly dependent with the vector joining
them. This is a necessary no-slip kinematic constraint; it does not compute
the contact trajectory or establish the rigid-body model.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ v ω p q : Fin 3 → ℝ,
    p ≠ q → v + crossProduct ω p = 0 → v + crossProduct ω q = 0 →
    crossProduct ω (p - q) = 0 ∧ ¬ LinearIndependent ℝ ![ω, p - q] := by
  sorry

end OMA.S_mo_207060