import Mathlib

/-!
# Fixed points of a delayed two-variable iteration

For the iteration xₖ₊₁ = f(xₖ,yₖ), yₖ₊₁ = g(xₖ₋₁,yₖ₋₁),
include the previous pair in the state. A fixed state of the resulting
first-order iteration is exactly a repeated pair (x,y) satisfying
x = f(x,y) and y = g(x,y). This gives the fixed-point equations for the
system in the question.

Source: https://mathoverflow.net/questions/369793
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_369793

def step {X Y : Type*} (f : X → Y → X) (g : X → Y → Y)
    (s : (X × Y) × (X × Y)) : (X × Y) × (X × Y) :=
  ((f s.1.1 s.1.2, g s.2.1 s.2.2), s.1)

theorem main : ∀ (X Y : Type*) (f : X → Y → X) (g : X → Y → Y)
    (s : (X × Y) × (X × Y)), step f g s = s ↔
      s.2 = s.1 ∧ f s.1.1 s.1.2 = s.1.1 ∧ g s.1.1 s.1.2 = s.1.2 := by sorry

end OMA.S_mo_369793