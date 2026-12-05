import Mathlib

/-!
# Finite degrees in a graph isomorphic to its line graph

Source: https://mathoverflow.net/questions/487188
Author: Dominic van der Zypen

The vertex type is ℕ as in the source. The neighbor set has extended
cardinality n, which requires the degree to be finite as well as
to equal the prescribed natural number.
-/

namespace OMA.S_mo_487188

theorem main :
    ∃ G : SimpleGraph ℕ, G.Connected ∧ Nonempty (G ≃g G.lineGraph) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ v : ℕ, (G.neighborSet v).encard = n := by
  sorry

end OMA.S_mo_487188
