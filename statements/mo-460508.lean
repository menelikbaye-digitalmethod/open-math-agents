import Mathlib

/-!
# Some version of graph removal lemma

Source: https://mathoverflow.net/questions/460508

For any `α > 0` and any finite simple graph `F`, there exists an integer `n₀` such that every
`F`-free simple graph `G` on `n > n₀` vertices contains a subgraph `H ≤ G` that has no graph
homomorphism `F →g H` (so `H` is `hom(F)`-free) and satisfies `e(H) ≥ e(G) - α n^2`.
-/

namespace OMA.S_mo_460508

theorem main :
    ∀ {V : Type*} [Fintype V] (F : SimpleGraph V) {α : ℝ}, 0 < α →
      ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ < n → ∀ (G : SimpleGraph (Fin n)),
        F.Free G →
        ∃ H : SimpleGraph (Fin n),
          H ≤ G ∧ IsEmpty (F →g H) ∧
          (G.edgeSet.ncard : ℝ) - α * (n : ℝ) ^ 2 ≤ (H.edgeSet.ncard : ℝ) := by
  sorry

end OMA.S_mo_460508
