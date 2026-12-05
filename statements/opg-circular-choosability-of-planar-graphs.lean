import Mathlib

/-!
# The ordinary list-colouring threshold of the planar tetrahedron

Source: https://www.openproblemgarden.org/op/circular_choosability_of_planar_graphs
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The planar complete graph on four vertices is considered in the
q = 1 case of circular list colouring, where the edge condition is
inequality of colours. Arbitrary lists of size four suffice,
whereas identical three-colour lists do not.
-/

namespace OMA.S_opg_circular_choosability_of_planar_graphs

theorem main :
    (∀ (p : ℕ) (L : Fin 4 → Finset (Fin p)), (∀ v, 4 ≤ (L v).card) →
      ∃ c : Fin 4 → Fin p, (∀ v, c v ∈ L v) ∧ Function.Injective c) ∧
    ¬ ∃ c : Fin 4 → Fin 3, Function.Injective c := by
  sorry

end OMA.S_opg_circular_choosability_of_planar_graphs