import Mathlib

/-!
# Poset of antichains of given cardinality

Source: https://mathoverflow.net/questions/371744
Credit: @zarnab222-dev

For a finite poset P the source orders the set A(P) of antichains by A <= A' iff for every x in A there is
y in A' with x <= y, and states: it is easy to see that A(P) is isomorphic to the distributive lattice of
order ideals of P via the map that associates an antichain to the order ideal it generates.
This states that claim: for every finite poset P, the map sending an antichain A to the order ideal it
generates (its lower closure) is a bijection from the antichains of P onto the order ideals (lower sets)
of P, and A <= A' in the order above iff the ideal of A is contained in the ideal of A'.
-/

namespace OMA.S_mo_371744

theorem main : ∀ (P : Type) [PartialOrder P] [Finite P],
    ∃ e : {A : Set P // IsAntichain (· ≤ ·) A} ≃ LowerSet P,
      (∀ A, e A = lowerClosure A.1) ∧
      ∀ A B, e A ≤ e B ↔ ∀ x ∈ A.1, ∃ y ∈ B.1, x ≤ y := by
  sorry

end OMA.S_mo_371744
