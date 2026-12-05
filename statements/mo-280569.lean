import Mathlib
/-! # Quotifiable Subcategories
https://mathoverflow.net/questions/280569

An exact reflection with a prescribed null subcategory identifies its target with the quotient by that subcategory. -/
namespace OMA.S_mo_280569
open CategoryTheory CategoryTheory.Limits
universe u v w t
theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{t} D] [Abelian D]
    (A : C → Prop) (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ C) [G.Full] [G.Faithful] (_ : F ⊣ G),
    (∀ X, A X ↔ IsZero (F.obj X)) →
    F.IsLocalization (fun _ _ f => A (kernel f) ∧ A (cokernel f)) := by sorry
end OMA.S_mo_280569
