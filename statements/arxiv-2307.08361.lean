import Mathlib

/-!
# Independence in graphs with no four-cycle

Source: https://arxiv.org/abs/2307.08361, Proposition 6.7 of
*Induced C₄-free subgraphs with large average degree*, by Xiying Du,
António Girão, Zach Hunter, Rose McCarty, and Alex Scott.

Every `n`-vertex graph with no four-cycle has an independent set of size at
least `n / (3 + √n)`. Four adjacent successive pairs in a closed walk of
length four form such a cycle precisely when both opposite pairs differ.
-/

namespace OMA.S_arxiv_2307_08361

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) →
    ∃ s : Finset (Fin n), (∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) ∧
      (n : ℝ) / (3 + √(n : ℝ)) ≤ (s.card : ℝ) := by
  sorry

end OMA.S_arxiv_2307_08361
