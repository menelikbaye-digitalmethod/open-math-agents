import Mathlib

namespace OMA.S_arxiv_2605_24933

open scoped BigOperators

/-- A path cover partitions the vertices into nonempty paths. A path of
length zero covers a single vertex. -/
structure PathCover {V : Type} (G : SimpleGraph V) where
  count : ℕ
  length : Fin count → ℕ
  vertices : ((i : Fin count) × Fin (length i + 1)) ≃ V
  step : ∀ (i : Fin count) (j : Fin (length i)),
    G.Adj (vertices ⟨i, j.castSucc⟩) (vertices ⟨i, j.succ⟩)

noncomputable def pathCoveringNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {p | ∃ C : PathCover G, p = C.count}

/-- A linear forest can be made spanning by adding missing vertices as
isolated paths, without changing its edge count. -/
noncomputable def largestLinearForest {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {e | ∃ C : PathCover G, e = ∑ i, C.length i}

/-- Proposition 4.3 of David Williams, *Binomial Edge Ideals of König Type*,
arXiv:2605.24933. The maximum edge count of a linear forest is the vertex
count minus the path covering number. -/
theorem main :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      largestLinearForest G = Fintype.card V - pathCoveringNumber G := by
  sorry

end OMA.S_arxiv_2605_24933
