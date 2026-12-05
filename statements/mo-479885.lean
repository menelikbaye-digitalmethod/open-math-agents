import Mathlib

/-! Source: https://mathoverflow.net/questions/479885 -/

namespace OMA.S_mo_479885

def extendedRelators {X : Type*} (R : Finset (FreeGroup X)) : Set (FreeGroup (X ⊕ Unit)) :=
  FreeGroup.map Sum.inl '' (R : Set (FreeGroup X)) ∪
    FreeGroup.map Sum.inr '' (∅ : Set (FreeGroup Unit))

/-- Adjoining one free generator to a finite group presentation reduces the triviality problem to the abelianness problem. -/
theorem main : ∀ (X : Type*) [Finite X] (R : Finset (FreeGroup X)),
  (∀ a b : PresentedGroup (extendedRelators R), a * b = b * a) ↔
  Subsingleton (PresentedGroup (R : Set (FreeGroup X))) := by sorry

end OMA.S_mo_479885
