import Mathlib

/-!
The question asks which trees on n vertices can be cut, by removing edges, into subtrees realizing
every partition of n. Each cut works because of the edge count of a tree, stated in this file: a
tree on n vertices has exactly n - 1 edges, so removing k edges leaves k + 1 components.

Source: https://mathoverflow.net/questions/397320
-/

namespace OMA.S_mo_397320

/-- A finite tree with n vertices has n - 1 edges (stated as #E + 1 = #V). -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet], G.IsTree →
    G.edgeFinset.card + 1 = Fintype.card V := by
  sorry

end OMA.S_mo_397320
