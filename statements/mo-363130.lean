import Mathlib

/-! Source: https://mathoverflow.net/questions/363130 -/

namespace OMA.S_mo_363130

open CategoryTheory CategoryTheory.Limits Opposite

/-- The linear dual of a vector space, acting on linear maps by transposition. -/
abbrev linearDual (K : Type) [Field K] : (ModuleCat.{0} K)ᵒᵖ ⥤ ModuleCat.{0} K where
  obj V := ModuleCat.of K (Module.Dual K (↑(unop V) : Type))
  map f := ModuleCat.ofHom f.unop.hom.dualMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance (K : Type) [Field K] : (linearDual K).PreservesZeroMorphisms where
  map_zero U V := by
    apply ModuleCat.hom_ext
    change (0 : (↑(unop V) : Type) →ₗ[K] (↑(unop U) : Type)).dualMap = 0
    exact LinearMap.ext fun f => LinearMap.ext fun _ => map_zero f

/-- Dualization exchanges the direction of all differentials. -/
abbrev complexDual (K : Type) [Field K] (c : ComplexShape ℤ) :
    (HomologicalComplex (ModuleCat.{0} K) c)ᵒᵖ ⥤
      HomologicalComplex (ModuleCat.{0} K) c.symm :=
  HomologicalComplex.opFunctor _ c ⋙ (linearDual K).mapHomologicalComplex c.symm

/-- The degreewise dual of a limit of degreewise finite-dimensional complexes is a colimit when the limit is also degreewise finite-dimensional. -/
theorem main : ∀ {K J : Type} [Field K] [SmallCategory J] (c : ComplexShape ℤ)
      (D : J ⥤ HomologicalComplex (ModuleCat.{0} K) c) (L : Cone D),
    (∀ j n, FiniteDimensional K ((D.obj j).X n)) →
    (∀ n, FiniteDimensional K (L.pt.X n)) →
    Nonempty (IsLimit L) →
    Nonempty (IsColimit ((complexDual K c).mapCocone L.op)) := by sorry

end OMA.S_mo_363130
