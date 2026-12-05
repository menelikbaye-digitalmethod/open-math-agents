import Mathlib

namespace OMA.S_mo_339745

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- MathOverflow 339745, first question. Must every continuous map from the
two-sphere into the plane have a nonempty relatively open set in its image
every point of which has at least two distinct preimages? -/
theorem main :
    ∀ f : C(Sphere, ℝ × ℝ),
      ∃ V : Set (Set.range f), V.Nonempty ∧ IsOpen V ∧
        ∀ y ∈ V, ∃ a b : Sphere, a ≠ b ∧ f a = y.val ∧ f b = y.val := by
  sorry

end OMA.S_mo_339745
