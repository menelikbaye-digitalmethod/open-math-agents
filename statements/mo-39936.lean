import Mathlib

/-!
# Is O(1) canonical only up to something?

Source: https://mathoverflow.net/questions/39936
Credit: @marcusbuffett

The identity of the projective bundle specifies the universal quotient
class. Any two representatives are related by a unique isomorphism
commuting with the quotient maps. This uses the epimorphism property of
the surjections of sheaves and applies to the universal class in
particular.
-/

open CategoryTheory

namespace OMA.S_mo_39936

structure Presentation {C : Type*} [Category C] (E : C) (IsLine : C → Prop) where
  target : C
  isLine : IsLine target
  quotient : E ⟶ target
  epi : Epi quotient

def RepresentsSame {C : Type*} [Category C] {E : C} {IsLine : C → Prop}
    (p q : Presentation E IsLine) : Prop :=
  ∃ e : p.target ≅ q.target, p.quotient ≫ e.hom = q.quotient

theorem main : ∀ {C : Type*} [Category C] {E : C} {IsLine : C → Prop}
    (p q : Presentation E IsLine), RepresentsSame p q →
      ∃! e : p.target ≅ q.target, p.quotient ≫ e.hom = q.quotient := by
  sorry

end OMA.S_mo_39936
