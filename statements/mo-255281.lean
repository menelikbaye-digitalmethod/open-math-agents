import Mathlib

/-! Source: https://mathoverflow.net/questions/255281 -/

namespace OMA.S_mo_255281

open scoped Matrix

/-- The kernel of the unsigned incidence matrix, restricted to the actual
edges, is identified with circulations on the bipartite double cover whose
weights agree on the two lifts of each edge. Orient the cover from the
left copy of the vertex set to the right copy. The two sums express zero
divergence in the left and right copies, respectively. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ e :
        {a : Sym2 V → ℝ // (∀ v ∉ G.edgeSet, a v = 0) ∧ G.incMatrix ℝ *ᵥ a = 0} ≃
        {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
          (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
          (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)},
        ∀ a i j, (e a).1 i j = a.1 s(i, j) := by sorry

end OMA.S_mo_255281
