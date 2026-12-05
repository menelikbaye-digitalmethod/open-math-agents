import Mathlib

namespace OMA.S_arxiv_2501_09455

open TopologicalSpace

private def countableDenseHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ D E : Set X, D.Countable → E.Countable → Dense D → Dense E →
    ∃ h : X ≃ₜ X, h '' D = E

/-- Agostini, Medini and Zdomskyy, arXiv:2501.09455, Conjecture 4.2
(https://arxiv.org/html/2501.09455).
Every separable metrizable Baire topological group with no isolated
points that is countable dense homogeneous contains a copy of Cantor
space, represented by the product `ℕ → Bool` of discrete two-point
spaces. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MetrizableSpace G] [SeparableSpace G] [BaireSpace G],
      (∀ x : G, ¬ IsOpen ({x} : Set G)) →
      countableDenseHomogeneous G →
      ∃ f : (ℕ → Bool) → G, Topology.IsEmbedding f := by
  sorry

end OMA.S_arxiv_2501_09455
