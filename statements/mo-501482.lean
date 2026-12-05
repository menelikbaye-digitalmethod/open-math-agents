import Mathlib

/-!
# Sufficient conditions for a limit of adjointable squares to be adjointable

Source: https://mathoverflow.net/questions/501482
Credit: @marcusbuffett
-/

namespace OMA.S_mo_501482

def LeftAdjointable {A B C D : Type*} [PartialOrder A] [PartialOrder B]
    [PartialOrder C] [PartialOrder D]
    (f : A → C) (g : B → D) (p : A → B) (q : C → D) : Prop :=
  q ∘ f = g ∘ p ∧
    ∃ (l : B → A) (r : D → C), GaloisConnection l p ∧ GaloisConnection r q ∧
      f ∘ l = r ∘ g

/-- A counterexample with a discrete two-object diagram. Posets are viewed
as categories and then as infinity categories via their nerves. For posets,
a left adjoint is the lower map of a Galois connection and invertibility of
the mate means equality of the two maps. The discrete limit is the product. -/
theorem main :
    ∃ f : (Bool × Bool) → (Bool × Bool) × Bool,
      Monotone f ∧
      LeftAdjointable f id Prod.fst (fun x => x.1.1) ∧
      LeftAdjointable f id Prod.snd (fun x => x.1.2) ∧
      ¬ LeftAdjointable f id id Prod.fst := by
  sorry

end OMA.S_mo_501482
