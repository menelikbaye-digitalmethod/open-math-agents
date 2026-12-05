import Mathlib

namespace OMA.S_mo_471051

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Ambient) 1
abbrev Polys := Fin 3 → MvPolynomial (Fin 3) ℝ

/-- The component of an ambient vector tangent to the unit sphere at `x`. -/
noncomputable def tangential (x : Sphere) (v : Ambient) : Ambient :=
  v - inner ℝ (x : Ambient) v • (x : Ambient)

/-- Evaluate three real polynomials in Cartesian coordinates and project to the tangent plane. -/
noncomputable def polyTangent (p : Polys) (x : Sphere) : Ambient :=
  tangential x (WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => (x : Ambient) j) (p i)))

/-- A finite polynomial certificate for extension, without any boundary regularity assumption. -/
theorem main :
    ∀ (Ω : Set Sphere), IsOpen Ω → closure Ω ≠ Set.univ →
    ∀ (G : C(↥(frontier Ω), Ambient)),
    (∀ y, inner ℝ (y.val : Ambient) (G y) = 0 ∧ ‖G y‖ = 1) →
    ((∃ F : C(↥(closure Ω), Ambient),
        (∀ x, inner ℝ (x.val : Ambient) (F x) = 0 ∧ ‖F x‖ = 1) ∧
        ∀ y, F (Set.inclusion frontier_subset_closure y) = G y) ↔
      ∃ p : Polys, (∀ x ∈ closure Ω, polyTangent p x ≠ 0) ∧
        ∀ y : ↥(frontier Ω), 0 < inner ℝ (G y) (polyTangent p y.val)) := by
  sorry

end OMA.S_mo_471051
