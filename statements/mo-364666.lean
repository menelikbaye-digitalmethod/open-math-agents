import Mathlib
/-! # A question on cokernel
https://mathoverflow.net/questions/364666

Tensor-functor formulation: L = A ⊗ -, R = Aᴿ ⊗ -, T = - ⊗ A.
The sandwich functor to bimodules is fully faithful by hypothesis, and its
underlying functor factors as R ⋙ T. Forgetting actions reflects isomorphisms.
H = (Aᴿ ⊗ x) ⊗ - and Y = y ⊗ A. Tensor functors preserve coequalizers by rigidity. -/
namespace OMA.S_mo_364666
open CategoryTheory CategoryTheory.Limits
universe v u
theorem main : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] [HasCoequalizers C]
    (L R T : C ⥤ C) (a : L ⊣ R) [PreservesColimitsOfShape WalkingParallelPair R]
    (F : C ⥤ D) [F.Full] [F.Faithful] (U : D ⥤ C) [U.ReflectsIsomorphisms]
    (_ : Nonempty (F ⋙ U ≅ R ⋙ T)) (H : C ⥤ C) [PreservesColimitsOfShape WalkingParallelPair H] (Y : C),
    Nonempty (IsColimit (Cofork.ofπ (H.map (a.counit.app Y))
      (show H.map (a.counit.app (L.obj (R.obj Y))) ≫ H.map (a.counit.app Y) =
        H.map (L.map (R.map (a.counit.app Y))) ≫ H.map (a.counit.app Y) by
        rw [← H.map_comp, ← H.map_comp]; simpa using congrArg H.map (a.counit.naturality (a.counit.app Y)).symm))) := by sorry
end OMA.S_mo_364666
