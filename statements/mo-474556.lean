import Mathlib
/-!
# Supremal Hausdorff dimension of the exceptional derivative set
Source: https://mathoverflow.net/questions/474556
Credit: @Aryan-Poonacha
The measurable-set formulation in the question specifies the real line.
The question had no accepted answer on 2026-11-29. It asks “What is the supremal Hausdorff dimension” at differentiable points satisfying the strict derivative bounds.
The supremum ranges over the admissible functions, with Lebesgue volume for almost everywhere.
-/
namespace OMA.S_mo_474556

open Set Metric MeasureTheory
open scoped NNReal ENNReal

theorem main : ∀ (ε : ℝ), 0 ≤ ε →
    sSup {d | ∃ f : ℝ → ℝ,
      (∃ K : ℝ≥0, LipschitzWith K f) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), |deriv f x| = 1) ∧
      d = dimH {x : ℝ | DifferentiableAt ℝ f x ∧
        ε < |deriv f x| ∧ |deriv f x| < 1 - ε}} =
      (if ε < (1 : ℝ) / 2 then 1 else 0) := by
  sorry

end OMA.S_mo_474556
