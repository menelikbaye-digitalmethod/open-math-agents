import Mathlib

namespace OMA.S_mo_484068

theorem main :
    (∀ f : Prop → Prop, Monotone f →
      ∃ j : Nucleus Prop, (∀ p, j p ↔ ∀ q : Prop, ((f q → q) ∧ (p → q)) → q) ∧
        IsLeast {i : Nucleus Prop | ∀ p, f p → i p} j) ∧
    (∀ (L : Type*) [Order.Frame L] (f : L → L), Monotone f →
      (∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q) →
        ∃ j : Nucleus L, (∀ p, j p = sInf {q | f q ≤ q ∧ p ≤ q}) ∧
          IsLeast {i : Nucleus L | ∀ p, f p ≤ i p} j) := by sorry

end OMA.S_mo_484068
