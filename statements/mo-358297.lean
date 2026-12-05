import Mathlib

/-!
# The smallest bipartite Turán case
The question asks for the maximum number of edges in an r-partite
r-uniform hypergraph avoiding K_l^r. For r = n = l = 2, such a bipartite
graph has at most three edges, and three edges can be attained. A Boolean
function records which of the four possible cross-edges are present.

Source: https://mathoverflow.net/questions/358297
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_358297

def edgeCount (e : Fin 2 → Fin 2 → Bool) : ℕ :=
  (Finset.univ.filter fun ij : Fin 2 × Fin 2 => e ij.1 ij.2 = true).card

theorem main : (∀ e : Fin 2 → Fin 2 → Bool,
    (∃ i j, e i j = false) → edgeCount e ≤ 3) ∧
    (∃ e : Fin 2 → Fin 2 → Bool, (∃ i j, e i j = false) ∧ edgeCount e = 3) := by sorry

end OMA.S_mo_358297