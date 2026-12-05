import Mathlib

/-!
# (op)Cartesian morphisms of Vector Bundles

Source: https://mathoverflow.net/questions/495171

The question asks: considering the forgetful functor `U : VBun → Top` from the category of
topological vector bundles into the category of topological spaces, is `U` a Grothendieck
fibration and/or opfibration?

This file formalizes both answers for the category `VBun` of finite-rank real topological
vector bundles over `TopCat.{0}`:
1. `U` is a Grothendieck fibration (`CategoryTheory.Functor.IsFibered U`), witnessed by
   pullback vector bundles;
2. `U` is not an opfibration: there exist a vector bundle `E`, a base space `B'`, and a
   continuous map `f : U.obj E ⟶ B'` that admits no cocartesian lift in `VBun`.
-/

namespace OMA.S_mo_495171

open CategoryTheory

/-- An object of `VBun`: a finite-rank real topological vector bundle over a topological space
`base : TopCat.{0}` with model fiber `Fin rank → ℝ`. -/
structure VBun : Type 1 where
  base : TopCat.{0}
  rank : ℕ
  fiber : base → Type
  fiberAdd : ∀ x, AddCommGroup (fiber x)
  fiberMod : ∀ x, Module ℝ (fiber x)
  fiberTop : ∀ x, TopologicalSpace (fiber x)
  totalTop : TopologicalSpace (Bundle.TotalSpace (Fin rank → ℝ) fiber)
  fiberBundle : @FiberBundle base (Fin rank → ℝ) _ _ fiber totalTop fiberTop
  vectorBundle :
    @VectorBundle ℝ base (Fin rank → ℝ) fiber _ (fun x => (fiberAdd x).toAddCommMonoid)
      fiberMod _ _ _ totalTop fiberTop fiberBundle

instance (E : VBun) (x : E.base) : AddCommGroup (E.fiber x) := E.fiberAdd x
instance (E : VBun) (x : E.base) : Module ℝ (E.fiber x) := E.fiberMod x
instance (E : VBun) (x : E.base) : TopologicalSpace (E.fiber x) := E.fiberTop x
instance (E : VBun) : TopologicalSpace (Bundle.TotalSpace (Fin E.rank → ℝ) E.fiber) := E.totalTop
instance (E : VBun) : FiberBundle (Fin E.rank → ℝ) E.fiber := E.fiberBundle
instance (E : VBun) : VectorBundle ℝ (Fin E.rank → ℝ) E.fiber := E.vectorBundle

namespace VBun

/-- A morphism of topological vector bundles: a continuous map on the base together with a
continuous fiberwise-`ℝ`-linear map on total spaces. -/
structure Hom (E₁ E₂ : VBun) : Type where
  base : E₁.base ⟶ E₂.base
  fiberMap : ∀ x : E₁.base, E₁.fiber x →ₗ[ℝ] E₂.fiber (base x)
  continuous_toTotalSpace :
    Continuous fun p : Bundle.TotalSpace (Fin E₁.rank → ℝ) E₁.fiber =>
      Bundle.TotalSpace.mk' (Fin E₂.rank → ℝ) (base p.proj) (fiberMap p.proj p.2)

/-- The induced map on total spaces of a bundle morphism. -/
def Hom.toTotalSpace {E₁ E₂ : VBun} (φ : Hom E₁ E₂)
    (p : Bundle.TotalSpace (Fin E₁.rank → ℝ) E₁.fiber) :
    Bundle.TotalSpace (Fin E₂.rank → ℝ) E₂.fiber :=
  ⟨φ.base p.proj, φ.fiberMap p.proj p.2⟩

instance : CategoryStruct VBun where
  Hom := Hom
  id E :=
    { base := 𝟙 E.base
      fiberMap := fun _ => LinearMap.id
      continuous_toTotalSpace := continuous_id }
  comp φ ψ :=
    { base := φ.base ≫ ψ.base
      fiberMap := fun x => (ψ.fiberMap (φ.base x)).comp (φ.fiberMap x)
      continuous_toTotalSpace := ψ.continuous_toTotalSpace.comp φ.continuous_toTotalSpace }

instance : Category VBun where
  id_comp φ := by rcases φ with ⟨b, f, c⟩; rfl
  comp_id φ := by rcases φ with ⟨b, f, c⟩; rfl
  assoc φ ψ χ := by rcases φ with ⟨b₁, f₁, c₁⟩; rcases ψ with ⟨b₂, f₂, c₂⟩; rcases χ with ⟨b₃, f₃, c₃⟩; rfl

/-- The forgetful functor from `VBun` to `TopCat.{0}`. -/
def U : VBun ⥤ TopCat.{0} where
  obj E := E.base
  map φ := φ.base

end VBun

/-- The forgetful functor `U : VBun ⥤ TopCat.{0}` is a Grothendieck fibration, but not an
opfibration. -/
theorem main :
    Functor.IsFibered VBun.U ∧
    ¬ ∀ (E : VBun) (B' : TopCat.{0}) (f : VBun.U.obj E ⟶ B'),
      ∃ (E' : VBun) (φ : E ⟶ E'), Functor.IsCocartesian VBun.U f φ := by
  sorry

end OMA.S_mo_495171
