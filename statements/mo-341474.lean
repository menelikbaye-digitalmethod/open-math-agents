import Mathlib

/-!
# Partitioning polygons into acute isosceles triangles

Source: https://mathoverflow.net/questions/341474
Credit: @bry789123-star

The post's method cuts a right triangle `ABC` (right angle at `C`) into two isosceles
triangles by joining the midpoint `M` of the hypotenuse `AB` to the opposite vertex `C`,
and notes that, except when the right triangle is itself isosceles, one of these two
isosceles triangles is acute and the other is obtuse. Stated here: `MA = MC` and `MB = MC`,
and if `CA ≠ CB` then one of the triangles `AMC`, `BMC` is acute (all angles `< π/2`) and
the other is obtuse (some angle `> π/2`). The post's actual question (the least number of
acute isosceles triangles needed to cut an `N`-gon) is not what is stated here.
-/

namespace OMA.S_mo_341474

open EuclideanGeometry

/-- The triangle `XYZ` is acute: all three angles are less than `π / 2`. -/
def IsAcute (X Y Z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∠ Y X Z < Real.pi / 2 ∧ ∠ X Y Z < Real.pi / 2 ∧ ∠ X Z Y < Real.pi / 2

/-- The triangle `XYZ` is obtuse: some angle is greater than `π / 2`. -/
def IsObtuse (X Y Z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Real.pi / 2 < ∠ Y X Z ∨ Real.pi / 2 < ∠ X Y Z ∨ Real.pi / 2 < ∠ X Z Y

theorem main : ∀ A B C : EuclideanSpace ℝ (Fin 2), A ≠ C → B ≠ C → ∠ A C B = Real.pi / 2 →
    (dist (midpoint ℝ A B) A = dist (midpoint ℝ A B) C ∧
      dist (midpoint ℝ A B) B = dist (midpoint ℝ A B) C) ∧
    (dist C A ≠ dist C B →
      (IsAcute A (midpoint ℝ A B) C ∧ IsObtuse B (midpoint ℝ A B) C) ∨
      (IsObtuse A (midpoint ℝ A B) C ∧ IsAcute B (midpoint ℝ A B) C)) := by
  sorry

end OMA.S_mo_341474
