import Mathlib

/-!
# A complete bipartite graph that is not (k, δ)-choosable

Source: https://arxiv.org/abs/2004.07457, Proposition 5 ("Asymmetric list sizes in bipartite
graphs")

A bipartite graph with parts A and B is (k_A, k_B)-choosable if for every assignment of lists of
k_A colours to the vertices of A and of k_B colours to the vertices of B there is a proper
colouring giving each vertex a colour from its list. For any δ, k ≥ 2 the complete bipartite
graph with |A| = δ^k and |B| = k is not (k, δ)-choosable: some such list assignment admits no
proper list colouring.
-/

namespace OMA.S_arxiv_2004_07457

theorem main : ∀ δ k : ℕ, 2 ≤ δ → 2 ≤ k →
    ∃ L : Fin (δ ^ k) ⊕ Fin k → Finset ℕ,
      (∀ a, (L (Sum.inl a)).card = k) ∧ (∀ b, (L (Sum.inr b)).card = δ) ∧
      ∀ c : Fin (δ ^ k) ⊕ Fin k → ℕ, (∀ v, c v ∈ L v) →
        ∃ u v, (completeBipartiteGraph (Fin (δ ^ k)) (Fin k)).Adj u v ∧ c u = c v := by
  sorry

end OMA.S_arxiv_2004_07457
