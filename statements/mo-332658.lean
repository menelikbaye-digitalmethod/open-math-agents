import Mathlib

/-!
# Minimum transitive dominating subtournament

Source: https://mathoverflow.net/questions/332658/minimum-transitive-dominating-subtournament

A tournament orients each pair of distinct vertices in exactly one direction.
A vertex outside a dominating set receives an edge from some vertex in the set.
A subtournament is transitive exactly when its edge relation is transitive on its vertices.
-/

namespace OMA.S_mo_332658

def Tournament {V : Type} (E : V → V → Prop) : Prop :=
  (∀ x, ¬ E x x) ∧ ∀ x y, x ≠ y → (E x y ↔ ¬ E y x)

def Good {V : Type} (E : V → V → Prop) (s : Finset V) : Prop :=
  (∀ x, x ∉ s → ∃ y ∈ s, E y x) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, E x y → E y z → E x z)

theorem main : ∀ k : ℕ, 0 < k → ∃ (V : Type) (_ : Finite V) (E : V → V → Prop),
    Tournament E ∧ (∃ s : Finset V, Good E s ∧ s.card = k) ∧
      ∀ s : Finset V, Good E s → k ≤ s.card := by
  sorry

end OMA.S_mo_332658
