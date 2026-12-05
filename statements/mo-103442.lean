import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Small 6-regular bipartite graphs without an 8-cycle

Source — https://mathoverflow.net/questions/103442

The target is the author's proposed bound of fewer than 100 vertices on
the minimum order. The graph is simple and nonempty. Only simple cycles
of length eight are excluded, and the index of the next vertex is taken
modulo eight.
-/

namespace OMA.S_mo_103442

open scoped Classical

def AdmitsGraph (n : ℕ) : Prop :=
  0 < n ∧ ∃ G : SimpleGraph (Fin n),
    G.IsBipartite ∧ (∀ v : Fin n, G.degree v = 6) ∧
    ¬ ∃ c : Fin 8 ↪ Fin n, ∀ i : Fin 8, G.Adj (c i) (c (i + 1))

theorem main : ∃ n : ℕ, IsLeast {k | AdmitsGraph k} n ∧ n < 100 := by
  sorry

end OMA.S_mo_103442
