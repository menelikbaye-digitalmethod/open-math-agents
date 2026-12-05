import Mathlib

/-!
# How can I show that the map of cut point is continuous?

Source: https://mathoverflow.net/questions/395864
Credit: @marcusbuffett

The proposed map takes finite real values. In the complete Riemannian
manifold given by the flat Euclidean plane, the exponential at the
origin sends a tangent vector to the same vector as a point. In every
unit direction the set in the proposed supremum is unbounded, so the
finite-real-valued map is undefined on this manifold.
-/

namespace OMA.S_mo_395864

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    Nonempty (Metric.sphere (0 : Plane) 1) ∧
    ∀ v ∈ Metric.sphere (0 : Plane) 1,
      ¬ BddAbove {s : ℝ | 0 < s ∧ dist (s • v) (0 : Plane) = s} := by
  sorry

end OMA.S_mo_395864
