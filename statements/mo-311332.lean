import Mathlib
/-! # Generators and relations of simplicial sets
https://mathoverflow.net/questions/311332 -/
namespace OMA.S_mo_311332
open CategoryTheory Opposite
universe u
structure Presentation where
  G : Type u
  dim : G → SimplexCategory
  R : Type u
  arity : R → SimplexCategory
  left : R → G
  right : R → G
  lmap : (r : R) → arity r ⟶ dim (left r)
  rmap : (r : R) → arity r ⟶ dim (right r)
def Assignment (P : Presentation.{u}) (X : SSet.{u}) := (g : P.G) → X.obj (op (P.dim g))
def Respects (P : Presentation.{u}) (X : SSet.{u}) (a : Assignment P X) : Prop := ∀ r, X.map (P.lmap r).op (a _) = X.map (P.rmap r).op (a _)
theorem main : ∀ P : Presentation.{u}, ∃ X : SSet.{u}, ∃ a : Assignment P X, Respects P X a ∧ ∀ (Y : SSet.{u}) (b : Assignment P Y), Respects P Y b → ∃! f : X ⟶ Y, ∀ g, f.app _ (a g) = b g := by sorry
end OMA.S_mo_311332
