import Mathlib

namespace OMA.S_arxiv_2101_00507

open SimpleGraph

/-- A graph `G` is `K_s`-saturated if it contains no copy of `K_s` (no `s`-clique) but adding any
new edge `uv` creates one. -/
def KSaturated {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
  G.CliqueFree s ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ edge u v).CliqueFree s

/-- `copies H G` is `N(H, G)`, the number of copies of `H` in `G`, i.e. the number of
subgraphs of `G` (a vertex set together with an edge set) that are isomorphic to `H`. -/
noncomputable def copies {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  Set.ncard {S : G.Subgraph | S.verts.ncard = Nat.card W ∧ Nonempty (S.coe ≃g H)}

/-- Ergemlidze, Methuku, Tait, Timmons, "Minimizing the number of complete bipartite graphs in a
`K_s`-saturated graph", arXiv:2101.00507, Theorem 1.2 (ii): for `n ≥ s ≥ 4`,
`sat(n, K_{1,2}, K_s) = (s-2) * C(n-1, 2) + (n-s+2) * C(s-2, 2)`, where `sat(n, H, F)` is the
minimum number of copies of `H` in an `n`-vertex `F`-saturated graph. (The paper's own proof
combines the Erdos-Hajnal-Moon theorem and the Kim-Kim-Kostochka-O bound on the degree sums.) -/
theorem main : ∀ n s : ℕ, 4 ≤ s → s ≤ n →
    IsLeast {N : ℕ | ∃ G : SimpleGraph (Fin n), KSaturated G s ∧
        copies (completeBipartiteGraph (Fin 1) (Fin 2)) G = N}
      ((s - 2) * Nat.choose (n - 1) 2 + (n - s + 2) * Nat.choose (s - 2) 2) := by sorry

end OMA.S_arxiv_2101_00507
