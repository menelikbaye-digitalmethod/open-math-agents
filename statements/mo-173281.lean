import Mathlib

/-!
The commuting-solution conclusion does not carry over to Lyndon's equation
twisted by two commuting automorphisms. For any u and v, setting both
automorphisms to conjugation by u and w = uv solves the twisted equation.
In the free group on two generators, u and v can therefore be noncommuting.

Source: https://mathoverflow.net/questions/173281
-/

namespace OMA.S_mo_173281

def solves {G : Type*} [Group G] (f g : MulAut G) (u v w : G) : Prop :=
  (f u * u) * (g v * v) = f (g w) * w

theorem main :
    (∀ (G : Type*) [Group G] (u v : G),
      solves (MulAut.conj u) (MulAut.conj u) u v (u * v)) ∧
    (∃ (f g : MulAut (FreeGroup Bool)) (u v w : FreeGroup Bool),
      Commute f g ∧ solves f g u v w ∧ ¬ Commute u v) := by sorry

end OMA.S_mo_173281
