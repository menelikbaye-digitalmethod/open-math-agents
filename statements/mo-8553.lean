import Mathlib

namespace OMA.S_mo_8553

/-- All algebraic seminorms, with no underlying continuity restriction. -/
noncomputable abbrev finest (E : Type*) [AddCommGroup E] [Module ℝ E] : TopologicalSpace E :=
  (SeminormFamily.moduleFilterBasis (fun p : Seminorm ℝ E => p)).topology

abbrev H := lp (fun _ : ℕ => ℝ) 2

/-- The strongest locally convex topology is functorial on spaces of continuous linear maps.
It is genuinely different from the listed operator topologies. -/
theorem main :
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E],
      letI := finest E
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧ T2Space E) ∧
    (∀ (E F : Type) [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
      (t : TopologicalSpace F) (f : E →ₗ[ℝ] F),
      letI := t
      PolynormableSpace ℝ F → @Continuous E F (finest E) t f) ∧
    (∀ (V W V' W' : Type) [AddCommGroup V] [AddCommGroup W]
      [AddCommGroup V'] [AddCommGroup W'] [Module ℝ V] [Module ℝ W]
      [Module ℝ V'] [Module ℝ W'] [TopologicalSpace V] [TopologicalSpace W]
      [TopologicalSpace V'] [TopologicalSpace W'] [IsTopologicalAddGroup W]
      [IsTopologicalAddGroup W'] [ContinuousSMul ℝ W] [ContinuousSMul ℝ W']
      (h : V' →L[ℝ] V) (g : W →L[ℝ] W'),
      @Continuous (V →L[ℝ] W) (V' →L[ℝ] W') (finest _) (finest _)
        (fun T => g.comp (T.comp h))) ∧
    (∀ T : ℝ →L[ℝ] H, ‖T‖ = ‖T 1‖) ∧
    (∃ f : (ℝ →L[ℝ] H) →ₗ[ℝ] ℝ,
      @Continuous (ℝ →L[ℝ] H) ℝ (finest _) inferInstance f ∧ ¬ Continuous f) := by
  sorry

end OMA.S_mo_8553
