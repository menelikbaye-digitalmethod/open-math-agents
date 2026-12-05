import Mathlib

/-!
# Shapes defined by points

Source: https://mathoverflow.net/questions/306703
Credit: @bry789123-star

The post uses the fact that through three non-collinear points `A, B, C` of the Euclidean plane
passes exactly one circle. That fact is what is stated here. The post's actual question (whether
the circle is the only plane curve with this uniqueness property among its similar copies) is
not what is stated.
-/

namespace OMA.S_mo_306703

theorem main : ∀ A B C : EuclideanSpace ℝ (Fin 2),
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃! S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)), A ∈ S ∧ B ∈ S ∧ C ∈ S := by
  sorry

end OMA.S_mo_306703
