import Mathlib

open Filter Set Topology

namespace OMA.S_mo_211704

/-- Integrates a function on the unit interval. The projection extends it to
the real line for Mathlib's interval integral. -/
noncomputable def unitIntervalIntegral (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (projIcc 0 1 zero_le_one t)

/-- MathOverflow 211704 asks for a real vector space topology in which the
sup-norm unit ball is compact and both endpoint evaluations and integration
preserve limits of sequences. No separation axiom is imposed. -/
theorem main :
    ∃ τ : TopologicalSpace C(unitInterval, ℝ),
      @IsTopologicalAddGroup C(unitInterval, ℝ) τ _ ∧
      @ContinuousSMul ℝ C(unitInterval, ℝ) _ _ τ ∧
      @IsCompact C(unitInterval, ℝ) τ {f | ‖f‖ ≤ 1} ∧
      ∀ (u : ℕ → C(unitInterval, ℝ)) (f : C(unitInterval, ℝ)),
        Tendsto u atTop (@nhds C(unitInterval, ℝ) τ f) →
          Tendsto (fun n => u n 0) atTop (𝓝 (f 0)) ∧
          Tendsto (fun n => u n 1) atTop (𝓝 (f 1)) ∧
          Tendsto (fun n => unitIntervalIntegral (u n)) atTop (𝓝 (unitIntervalIntegral f)) := by sorry

end OMA.S_mo_211704
