import Mathlib
/-! # Tangential normal invariant isomorphism
https://mathoverflow.net/questions/455836

The free-basepoint step after stable adjunction, for an arbitrary pointed target
(in particular the zeroth infinite loop space of the sphere spectrum).
-/
namespace OMA.S_mo_455836
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
def Based (X : Type*) [TopologicalSpace X] (y : Y) := {f : C(X ⊕ Unit,Y) // f (.inr ()) = y}
def restrict {y : Y} (f : Based X y) : C(X,Y) := f.val.comp ⟨Sum.inl, continuous_inl⟩
def rel {y : Y} (f g : Based X y) : Prop := ∃ H : f.val.Homotopy g.val, ∀ t, H (t,.inr ()) = y
/-- Restriction is onto even before passing to classes, and identifies exactly
based homotopy upstairs with ordinary (unbased) homotopy downstairs. -/
theorem main : ∀ (y : Y), Function.Surjective (@restrict X Y _ _ y) ∧
  ∀ f g : Based X y, rel f g ↔ (restrict f).Homotopic (restrict g) := by sorry
end OMA.S_mo_455836
