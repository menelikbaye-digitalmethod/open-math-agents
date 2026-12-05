import Mathlib

namespace OMA.S_mo_370729

open CategoryTheory

/-- `TopCat.{0}` is neither cartesian closed nor locally cartesian closed, yet nontrivial
exponential objects such as `[0, 1]` exist in `TopCat.{0}`. -/
theorem main :
    IsEmpty (MonoidalClosed TopCat.{0}) ∧
    (∃ B : TopCat.{0},
      letI : CartesianMonoidalCategory (Over B) :=
        CartesianMonoidalCategory.ofHasFiniteProducts (C := Over B)
      IsEmpty (MonoidalClosed (Over B))) ∧
    Nonempty (Closed (TopCat.of (Set.Icc (0 : ℝ) 1))) := by
  sorry

end OMA.S_mo_370729
