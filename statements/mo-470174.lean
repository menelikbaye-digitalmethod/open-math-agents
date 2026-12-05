import Mathlib
/-! # Cohomology of a differentiable stack: evaluation at a point
https://mathoverflow.net/questions/470174

At degree p the geometric inputs are the p+1 prism maps from the nerve
level X to the next nerve level Y (insert the component of the natural
transformation between the f-image head and the g-image tail).  We work in
any category of spaces, in particular in the category of smooth manifolds.
Restriction to a test space, including a point, is also a pullback.
-/
namespace OMA.S_mo_470174
open CategoryTheory Opposite
universe u v w
theorem main : ∀ (C : Type u) [Category.{v} C] (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (p : ℕ) (X Y : C) (h : Fin (p+1) → (X ⟶ Y)),
    ∃ H : F.obj (op Y) ⟶ F.obj (op X), ∀ (T : C) (a : T ⟶ X),
      H ≫ F.map a.op = ∑ i, ((-1 : ℤ) ^ i.val) • F.map ((a ≫ h i).op) := by sorry
end OMA.S_mo_470174
