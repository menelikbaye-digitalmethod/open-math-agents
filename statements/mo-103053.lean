import Mathlib

/-! Techniques for refining or constraining a Voronoi diagram?
Source: https://mathoverflow.net/questions/103053 -/
namespace OMA.S_mo_103053

theorem main :
    ∀ {X : Type*} [MetricSpace X] (K : Set X), IsCompact K →
      ∀ (stations : Finset X), (↑stations : Set X) ⊆ K →
      ∀ (D : ℝ), 0 < D →
      ∃ extra : Finset X, (↑extra : Set X) ⊆ K ∧ Disjoint (↑stations : Set X) (↑extra : Set X) ∧
        let sites : Set X := (stations : Set X) ∪ (extra : Set X)
        let cell := fun s : X => {x ∈ K | ∀ t ∈ sites, dist x s ≤ dist x t}
        (∀ x ∈ K, ∃ s ∈ sites, x ∈ cell s) ∧
        (∀ s ∈ sites, ∀ x ∈ cell s, dist x s ≤ D / 2) ∧
        (∀ s ∈ sites, ∀ x ∈ cell s, ∀ y ∈ cell s, dist x y ≤ D) := by
  sorry

end OMA.S_mo_103053
