import Mathlib

/-!
# Do five colors suffice for rectangle tilings?

Source: https://mathoverflow.net/questions/408200.
The two listed contacts are a common corner and an intersection containing
part of an edge of positive length. The rectangles need not fill a
prescribed shape. The source gives lower and upper bounds of five and six.
-/

namespace OMA.S_mo_408200

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Rectangle where
  origin : Plane
  firstSide : Plane
  secondSide : Plane
  firstSide_ne : firstSide ≠ 0
  secondSide_ne : secondSide ≠ 0
  perpendicular : inner ℝ firstSide secondSide = 0

def Rectangle.points (R : Rectangle) : Set Plane :=
  {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
    p = R.origin + a • R.firstSide + b • R.secondSide}

def Rectangle.corners (R : Rectangle) : Set Plane :=
  {R.origin, R.origin + R.firstSide, R.origin + R.secondSide,
    R.origin + R.firstSide + R.secondSide}

def Touch (R S : Rectangle) : Prop :=
  (R.corners ∩ S.corners).Nonempty ∨
    ∃ p ∈ R.points ∩ S.points, ∃ q ∈ R.points ∩ S.points, p ≠ q

theorem main :
    ∀ (n : ℕ) (R : Fin n → Rectangle),
      (∀ i j, i ≠ j → Disjoint (interior (R i).points) (interior (R j).points)) →
      ∃ color : Fin n → Fin 5, ∀ i j, i ≠ j → Touch (R i) (R j) → color i ≠ color j := by
  sorry

end OMA.S_mo_408200
