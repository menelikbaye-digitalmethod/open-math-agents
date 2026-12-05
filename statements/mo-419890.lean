import Mathlib

namespace OMA.S_mo_419890

def classProd (A B : ZFSet → Prop) : ZFSet → Prop :=
  fun z => ∃ a, A a ∧ ∃ b, B b ∧ z = ZFSet.pair a b

/-- What's the best way to define Cartesian products as operating on classes? Is there such a way?

Source: https://mathoverflow.net/questions/419890

A class is represented by a predicate on `ZFSet`.  The class-comprehension
formula for the product uses only set quantifiers and membership in the two
class parameters.  The resulting class has the ordered-pair introduction and
elimination law, and agrees with the ordinary product for sets.
-/
theorem main :
    (∀ (A B : ZFSet → Prop), ∃! C : ZFSet → Prop,
      ∀ z, C z ↔ ∃ a, A a ∧ ∃ b, B b ∧ z = ZFSet.pair a b) ∧
    (∀ (A B : ZFSet → Prop) (a b : ZFSet),
      classProd A B (ZFSet.pair a b) ↔ A a ∧ B b) ∧
    (∀ (s t z : ZFSet),
      classProd (fun x => x ∈ s) (fun x => x ∈ t) z ↔ z ∈ s.prod t) := by
  sorry

end OMA.S_mo_419890
