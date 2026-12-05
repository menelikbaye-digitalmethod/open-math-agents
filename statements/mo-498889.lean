import Mathlib

/-! Source: https://mathoverflow.net/questions/498889 -/

namespace OMA.S_mo_498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

/-- Pasting and cancellation are properties of strongly Cartesian arrows over any functor. Ordinary pullback squares are exactly such arrows for the codomain functor. -/
theorem main :     (∀ (E B : Type*) [Category E] [Category B] (p : E ⥤ B)
      (a b c : E) (f : a ⟶ b) (g : b ⟶ c),
      IsStronglyCartesian p (p.map g) g →
      (IsStronglyCartesian p (p.map f) f ↔
       IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g))) ∧
    (∀ (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b),
      IsStronglyCartesian Arrow.rightFunc f.right f ↔
        IsPullback f.left a.hom b.hom f.right) := by sorry

end OMA.S_mo_498889
