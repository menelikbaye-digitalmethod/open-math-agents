import Mathlib

namespace OMA.S_mo_416771

/--
Title: Maps defined on the set of Turing degrees
Source: https://mathoverflow.net/questions/416771

A precise order-theoretic answer to the question: in every join
semilattice with bottom containing `⊥ < a < b`, joining with `a` gives a
Scott-continuous self-map which is neither constant nor the identity.  The
Turing degrees have such a chain, so this applies to them.
-/
theorem main :
    ∀ {α : Type} [SemilatticeSup α] [OrderBot α]
      (a b : α), ⊥ < a → a < b →
      ∃ f : α → α,
        ScottContinuous f ∧
        (∀ x, f x = x ⊔ a) ∧
        f ⊥ ≠ ⊥ ∧
        f b = b ∧
        (∃ x y : α, f x ≠ f y) ∧
        (∃ x : α, f x ≠ x) := by
  sorry

end OMA.S_mo_416771
