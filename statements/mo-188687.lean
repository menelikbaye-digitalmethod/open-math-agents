import Mathlib

/-! Source: https://mathoverflow.net/questions/188687 -/

namespace OMA.S_mo_188687

open CategoryTheory

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-- In a square of adjunctions, the canonical comparison of the two left-adjoint composites is invertible if the top left adjoint and the bottom right adjoint are fully faithful. -/
theorem main : ∀ (A : Type u₁) (B : Type u₂) (C : Type u₃) (D : Type u₄)
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    (Gₗ : B ⥤ A) (G : A ⥤ B) (Fₗ : D ⥤ C) (F : C ⥤ D)
    (K : A ⥤ C) (H : B ⥤ D)
    (adjG : Gₗ ⊣ G) (adjF : Fₗ ⊣ F)
    [Gₗ.Full] [Gₗ.Faithful] [F.Full] [F.Faithful]
    (θ : G ⋙ H ≅ K ⋙ F) (b : B),
    IsIso ((Fₗ.map (H.map (adjG.unit.app b))) ≫
      Fₗ.map (θ.hom.app (Gₗ.obj b)) ≫ adjF.counit.app (K.obj (Gₗ.obj b))) := by sorry

end OMA.S_mo_188687
