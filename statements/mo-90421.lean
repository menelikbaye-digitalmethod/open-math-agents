import Mathlib

/-! Source: https://mathoverflow.net/questions/90421 -/

namespace OMA.S_mo_90421

open CategoryTheory

universe u v w

/-- An equation between parallel natural transformations of presheaves. -/
structure Equation (C : Type u) [Category.{v} C] where
  X : Cᵒᵖ ⥤ Type w
  Y : Cᵒᵖ ⥤ Type w
  left : X ⟶ Y
  right : X ⟶ Y

/-- The equation holds after evaluating at a single object. -/
def Equation.atObj {C : Type u} [Category.{v} C] (e : Equation.{u,v,w} C)
    (x : Cᵒᵖ) : Prop :=
  e.left.app x = e.right.app x

/-- The equation holds in the presheaf category. -/
def Equation.holds {C : Type u} [Category.{v} C] (e : Equation.{u,v,w} C) : Prop :=
  e.left = e.right

/-- Universal Horn implications of equations transfer from sets to presheaves by evaluation. -/
theorem main : ∀ {C : Type u} [Category.{v} C] (premises : List (Equation.{u,v,w} C))
    (conclusion : Equation.{u,v,w} C),
    (∀ x : Cᵒᵖ, (∀ e ∈ premises, e.atObj x) → conclusion.atObj x) →
    (∀ e ∈ premises, e.holds) → conclusion.holds := by sorry

end OMA.S_mo_90421
