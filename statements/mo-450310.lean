import Mathlib

/-!
# Maximal perimeters of plane sections of a convex body

Source: https://mathoverflow.net/questions/450310
Credit: @ijohanne

A linear isometric embedding of the Euclidean plane specifies the section's
direction. Translating its image through all points of space gives every
parallel section. We measure each convex section in plane coordinates by
Cauchy's planar perimeter formula, the integral of its projection widths over
a half-turn.
-/

namespace OMA.S_mo_450310

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Width of a plane set in the direction of polar angle θ. -/
noncomputable def width (S : Set Plane) (θ : ℝ) : ℝ :=
  Metric.diam ((fun x : Plane => x 0 * Real.cos θ + x 1 * Real.sin θ) '' S)

/-- Perimeter of the section in the plane passing through p parallel to the
image of e. Empty and point sections have width zero in every direction. -/
noncomputable def sectionPerimeter (K : Set Space) (e : Plane →ₗᵢ[ℝ] Space) (p : Space) : ℝ :=
  ∫ θ in 0..Real.pi, width {x : Plane | p + e x ∈ K} θ

/-- If every direction gives the same maximal section perimeter, the body is
a Euclidean ball. -/
theorem main :
    ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∃ P : ℝ, ∀ e : Plane →ₗᵢ[ℝ] Space,
        IsGreatest (Set.range (sectionPerimeter K e)) P) →
      ∃ (c : Space) (r : ℝ), 0 < r ∧ K = Metric.closedBall c r := by
  sorry

end OMA.S_mo_450310
