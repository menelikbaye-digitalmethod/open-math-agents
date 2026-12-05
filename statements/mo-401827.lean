import Mathlib

/-!
# Joins, weak suprema, and witness suprema

Source: https://mathoverflow.net/questions/401827

The weak supremum is precisely the least upper bound, by a constructive
equivalence. For the stronger definition with excess interpreted as `¬ (≤)`,
the difference is already visible in the two-element Boolean order.
For the inhabited set containing false and containing true conditionally on
`p`, true is a weak supremum iff `¬¬p) and a witness supremum iff `p`.
-/

namespace OMA.S_mo_401827

def weakSup {X : Type} [Preorder X] (S : Set X) (w : X) : Prop :=
  (∀ a ∈ S, a ≤ w) ∧ ∀ b, (∀ a ∈ S, a ≤ b) → w ≤ b

def witnessSup {X : Type} [Preorder X] (S : Set X) (w : X) : Prop :=
  (∀ a ∈ S, a ≤ w) ∧ ∀ b, ¬ w ≤ b → ∃ a ∈ S, ¬ a ≤ b

def conditionalSet (p : Prop) : Set Bool :=
  {b | b = false ∨ p}

theorem main :
    (∀ (X : Type) [Preorder X] (S : Set X) (w : X), weakSup S w ↔ IsLUB S w) ∧
    (∀ p : Prop, (weakSup (conditionalSet p) true ↔ ¬¬p) ∧
      (witnessSup (conditionalSet p) true ↔ p)) := by
  sorry

end OMA.S_mo_401827
