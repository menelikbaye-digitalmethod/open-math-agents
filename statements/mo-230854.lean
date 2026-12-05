import Mathlib

namespace OMA.S_mo_230854

open scoped BoundedContinuousFunction

/-- MathOverflow 230854 asks whether a bounded continuous complex-valued function that is
approximately right-invariant under a closed cocompact subgroup can be approximated on any
compact set by a globally right-invariant bounded continuous function. Compactness of the coset
space expresses cocompactness, and the bounds on compact sets are written pointwise.
Gábor Szabó's answer cites Lemma 2.8 of https://arxiv.org/abs/1804.04411v1. -/
theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
      (H : Subgroup G), IsClosed (H : Set G) → IsCompact (Set.univ : Set (G ⧸ H)) →
    ∀ (ε : ℝ), 0 < ε → ∀ (K : Set G), IsCompact K →
    ∃ (δ : ℝ) (K₁ : Set G) (K₂ : Set H), 0 < δ ∧ IsCompact K₁ ∧ IsCompact K₂ ∧
      ∀ f₁ : G →ᵇ ℂ, ‖f₁‖ ≤ 1 →
        (∀ g ∈ K₁, ∀ h ∈ K₂, ‖f₁ (g * (h : G)) - f₁ g‖ ≤ δ) →
        ∃ f₂ : G →ᵇ ℂ, (∀ (g : G) (h : H), f₂ (g * (h : G)) = f₂ g) ∧
          ∀ g ∈ K, ‖f₂ g - f₁ g‖ ≤ ε := by
  sorry

end OMA.S_mo_230854
