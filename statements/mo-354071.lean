import Mathlib

/-!
# Dimension bounds for embeddings of compact p-adic Lie groups

Source: https://mathoverflow.net/questions/354071
Credit: @futurum-dev

Over a nonarchimedean local field K of characteristic zero, does every compact
n-dimensional analytic Lie group embed as a closed subgroup of the additive group
of the integers of K to the power n, or of GLₙ(K)? In particular, does it work in
dimension one over the p-adics? The answer to both is no.

The additive target is written in ambient coordinates: its entries have norm at
most one. The valuation ring is closed, so a closed embedding into it gives exactly
a closed embedding into the ambient vector space with image in that unit ball.
-/

namespace OMA.S_mo_354071

open scoped Manifold ContDiff

def EmbeddingClaim (K : Type) [NontriviallyNormedField K] (n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E],
    Module.finrank K E = n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
      [ChartedSpace E G] [LieGroup 𝓘(K, E) ω G],
    (∃ f : G →* Multiplicative (Fin n → K),
      Topology.IsClosedEmbedding f ∧ ∀ x i, ‖(f x).toAdd i‖ ≤ 1) ∨
    (∃ f : G →* Matrix.GeneralLinearGroup (Fin n) K, Topology.IsClosedEmbedding f)

theorem main :
    (¬ ∀ (K : Type) [NontriviallyNormedField K] [LocallyCompactSpace K]
      [IsUltrametricDist K] [CharZero K] (n : ℕ), EmbeddingClaim K n) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ EmbeddingClaim ℚ_[p] 1 := by
  sorry

end OMA.S_mo_354071
