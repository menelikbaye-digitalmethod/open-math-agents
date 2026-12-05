import Mathlib
/-! # How do I find abelian subcategories of periodic triangulated categories?
https://mathoverflow.net/questions/131169

Obstruction to the proposed heart construction: every object in the heart
of a t-structure is zero if the shift has positive period. -/
namespace OMA.S_mo_131169
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (n : ℤ), 0 < n → (shiftFunctor C n ≅ 𝟭 C) → ∀ (X : C) [t.IsLE X 0] [t.IsGE X 0], IsZero X := by sorry
end OMA.S_mo_131169
