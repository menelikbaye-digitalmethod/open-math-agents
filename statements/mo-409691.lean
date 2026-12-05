import Mathlib
/-! # Commutation of mixed derived functors on a common adapted resolution
https://mathoverflow.net/questions/409691 -/
namespace OMA.S_mo_409691
open CategoryTheory CategoryTheory.Limits
universe v u
variable {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
abbrev Cx (A : Type u) [Category.{v} A] [Abelian A] := CochainComplex A ℤ
abbrev cx {X Y : Type u} [Category.{v} X] [Category.{v} Y] [Abelian X] [Abelian Y]
    (F : X ⥤ Y) [F.Additive] := F.mapHomologicalComplex (ComplexShape.up ℤ)

theorem main : ∀ [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) (G : A ⥤ A) (H : B ⥤ B) [F.Additive] [G.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits H]
    (e : G ⋙ F ≅ F ⋙ H)
    (RF : DerivedCategory A ⥤ DerivedCategory B) (LG : DerivedCategory A ⥤ DerivedCategory A)
    (LH : DerivedCategory B ⥤ DerivedCategory B)
    (f : cx F ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
    (g : DerivedCategory.Q ⋙ LG ⟶ cx G ⋙ DerivedCategory.Q)
    (h : DerivedCategory.Q ⋙ LH ⟶ cx H ⋙ DerivedCategory.Q)
    [RF.IsRightDerivedFunctor f (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    [LG.IsLeftDerivedFunctor g (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    [LH.IsLeftDerivedFunctor h (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]
    (T : Cx A ⥤ Cx A) (r : T ⋙ DerivedCategory.Q ≅ DerivedCategory.Q),
    (∀ X, IsIso (f.app (T.obj X))) → (∀ X, IsIso (g.app (T.obj X))) →
    (∀ X, IsIso (f.app ((cx G).obj (T.obj X)))) →
    (∀ X, IsIso (h.app ((cx F).obj (T.obj X)))) → Nonempty (LG ⋙ RF ≅ RF ⋙ LH) := by sorry
end OMA.S_mo_409691
