import Mathlib

/-! # Factorization of a map through a square
Source: https://mathoverflow.net/questions/229115

A sufficient condition for every morphism to be in the image: the structure
map on A is split monic and the twice-iterated structure map on B is zero.
This works in any preadditive category with an additive endofunctor, hence
also in the derived-category setting of the question.
-/
namespace OMA.S_mo_229115
open CategoryTheory
variable {C : Type*} [Category C] [Preadditive C]
theorem main : ∀ (F : C ⥤ C) [F.Additive] (A B : C)
    (α : F.obj A ⟶ A) (β : F.obj B ⟶ B)
    (s : A ⟶ F.obj A) (hs : α ≫ s = 𝟙 (F.obj A))
    (hβ : F.map β ≫ β = 0),
    Function.Surjective (fun ψ : A ⟶ B => F.map ψ ≫ β - α ≫ ψ) := by sorry
end OMA.S_mo_229115
