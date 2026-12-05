import Mathlib

/-! # Center-stable manifold theorem on manifold with boundary
https://mathoverflow.net/questions/360940 -/

namespace OMA.S_mo_360940

/-- A counterexample on the closed half-line. Smoothness of the diffeomorphism
and its inverse at the boundary is witnessed by ambient smooth extensions.
There is no embedded smooth disk centered at the fixed point with full stable
tangent, even before imposing forward invariance. In dimension one full stable
tangent means that the disk parametrization has nonzero derivative. -/
theorem main :
    ∃ F G : ℝ → ℝ,
      ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ G ∧
      Set.MapsTo F (Set.Ici 0) (Set.Ici 0) ∧
      Set.MapsTo G (Set.Ici 0) (Set.Ici 0) ∧
      Set.LeftInvOn G F (Set.Ici 0) ∧ Set.RightInvOn G F (Set.Ici 0) ∧
      F 0 = 0 ∧ |deriv F 0| < 1 ∧
      ¬ ∃ (r : ℝ) (γ : ℝ → ℝ),
        0 < r ∧ ContDiffOn ℝ 1 γ (Set.Icc (-r) r) ∧
        Topology.IsEmbedding (fun t : Set.Icc (-r) r => γ t) ∧
        Set.MapsTo γ (Set.Icc (-r) r) (Set.Ici 0) ∧
        γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
        Set.MapsTo F (γ '' Set.Icc (-r) r) (γ '' Set.Icc (-r) r) := by
  sorry

end OMA.S_mo_360940
