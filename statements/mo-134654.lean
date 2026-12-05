import Mathlib
/-! # Assumption in Brown Representability Theorem
https://mathoverflow.net/questions/134654

Work in one arbitrary degree, with the underlying contravariant functor of
unreduced cohomology. Restriction is along the inclusion of the basepoint.
The reduced group is its kernel; the coefficient group is the other summand.
-/
namespace OMA.S_mo_134654
open CategoryTheory
universe u
abbrev pt := TopCat.of PUnit.{u+1}
def incl (X : TopCat.{u}) (x : X) : pt ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)
def res (E : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : TopCat.{u}) (x : X) := (E.map (incl X x).op).hom

theorem main : ∀ (E : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : TopCat.{u}) (x : X),
    (∃ e : E.obj (.op X) ≃+ (res E X x).ker × E.obj (.op pt), ∀ a, (e a).2 = res E X x a) ∧
    Subsingleton (res E pt PUnit.unit).ker := by sorry
end OMA.S_mo_134654
