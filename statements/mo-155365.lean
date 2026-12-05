import Mathlib

namespace OMA.S_mo_155365

open CategoryTheory

universe u v w t

/-- A pointed category with arrows (H, H target-point ← source data in the opposite fibre). -/
abbrev PointedCat := Grothendieck Cat.opFunctor.{t,w}

/-- All categories in the pullback square are written in the opposite of the fibration convention. -/
abbrev Total {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Cat.{t,w}) :=
  Grothendieck (F ⋙ Cat.opFunctor)

abbrev comparison {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Cat.{t,w}) :
    Total F ⥤ PointedCat := Grothendieck.pre Cat.opFunctor F

/-- Strict pullback comparison on objects and on each hom-set. -/
theorem main : ∀ (C : Type u) [Category.{v} C] (F : Cᵒᵖ ⥤ Cat.{t,w}),
    Function.Bijective (fun X : Total F =>
      (⟨(X.base, (comparison F).obj X), rfl⟩ :
        {p : Cᵒᵖ × PointedCat // F.obj p.1 = p.2.base})) ∧
    ∀ X Y : Total F, Function.Bijective (fun f : X ⟶ Y =>
      (⟨(f.base, (comparison F).map f), rfl⟩ :
        {p : (X.base ⟶ Y.base) × ((comparison F).obj X ⟶ (comparison F).obj Y) //
          F.map p.1 = p.2.base})) := by
  sorry

end OMA.S_mo_155365
