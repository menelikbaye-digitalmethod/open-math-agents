import Mathlib

/-! # Is there a concept of a map of Grothendieck sites having dense image?

The proposed nonempty-object test on the small étale site of a scheme.
Source: https://mathoverflow.net/questions/481252
-/

namespace OMA.S_mo_481252

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main : ∀ (X Y : Scheme.{u}) (f : X ⟶ Y),
    (∀ (U : Scheme.{u}) (g : U ⟶ Y), Etale g → Nonempty ↥U →
      Nonempty ↥(pullback f g)) ↔ DenseRange ⇑f := by sorry

end OMA.S_mo_481252
