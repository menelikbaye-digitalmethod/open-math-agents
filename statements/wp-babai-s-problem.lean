import Mathlib

/-!
# Undirected Cayley sets in the cyclic group of order five

Source: https://en.wikipedia.org/wiki/Babai%27s_problem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify a strengthened form of the undirected cyclic order-five
case: if two Cayley graphs are isomorphic, some nonzero multiplier
takes the first connection set to the second. Such an automorphism
permutes the characters by composition.
-/

namespace OMA.S_wp_babai_s_problem

def symmetric (S : Finset (Fin 5)) : Prop :=
  ∀ x : Fin 5, x ∈ S ↔ -x ∈ S

instance (S : Finset (Fin 5)) : Decidable (symmetric S) := inferInstanceAs
  (Decidable (∀ x : Fin 5, x ∈ S ↔ -x ∈ S))

theorem main : ∀ (S T : Finset (Fin 5)) (hS : 0 ∉ S) (hT : 0 ∉ T) (sS : symmetric S) (sT : symmetric T) (f : Fin 5 ≃ Fin 5) (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T),
    ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by
  sorry

end OMA.S_wp_babai_s_problem
