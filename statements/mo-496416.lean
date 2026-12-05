import Mathlib

/-! # Slice of derived categories
https://mathoverflow.net/questions/496416

The obstruction applies both before and after deriving: take `C` to be QCoh(X)
or its bounded derived category, and `A` the indicated nonzero sheaf (in degree zero
in the second case). The abelian input to the proposed RHS does not exist, and the
LHS cannot even be equivalent to a preadditive category.
-/
namespace OMA.S_mo_496416
open CategoryTheory CategoryTheory.Limits
universe u v u' v'
theorem main : ∀ (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (A : C),
    𝟙 A ≠ 0 → (¬ Nonempty (Preadditive (Over A))) ∧
    (∀ (D : Type u') [Category.{v'} D] [Preadditive D], ¬ Nonempty (Over A ≌ D)) := by sorry
end OMA.S_mo_496416
