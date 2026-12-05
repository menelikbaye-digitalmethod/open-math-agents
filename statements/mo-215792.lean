import Mathlib

/-!
# A boundary criterion for positive invariance of initial states
Source: https://mathoverflow.net/questions/215792

A short-time inward condition is needed only at boundary points reached by
the initial states. In the interior it follows from continuity. For a closed
neighborhood N, this proves that all forward trajectories from Init stay in N.
-/

namespace OMA.S_mo_215792

theorem main :
    ∀ {X : Type*} [TopologicalSpace X] (φ : ℝ → X → X) (N Init : Set X),
      (∀ x, φ 0 x = x) → (∀ s t x, φ (s + t) x = φ s (φ t x)) →
      (∀ x, Continuous fun t => φ t x) → IsClosed N → Init ⊆ N →
      (∀ x ∈ Init, ∀ t ≥ 0, φ t x ∈ frontier N →
        ∃ δ > (0 : ℝ), ∀ s ∈ Set.Ico 0 δ, φ s (φ t x) ∈ N) →
      ∀ x ∈ Init, ∀ t ≥ 0, φ t x ∈ N := by
  sorry

end OMA.S_mo_215792
