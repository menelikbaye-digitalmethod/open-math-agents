import Mathlib

open scoped ENNReal NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_294813

variable {Ω : Type*}

def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n+1), X j ω

noncomputable def sampleAverage (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  partialSum X n ω / ((n : ℝ)+1)

noncomputable def runningMax (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun n ↦ sampleAverage X n ω)

noncomputable def allMax (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ n, sampleAverage X n ω

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ),
    (∀ n, Measurable (X n)) → iIndepFun X μ →
    (∀ n, IdentDistrib (X n) (X 0) μ μ) → MemLp (X 0) 2 μ →
    Integrable (allMax X) μ ∧ ∀ N : ℕ,
      Integrable (runningMax X N) μ ∧
      0 ≤ (∫ ω, allMax X ω ∂μ) - ∫ ω, runningMax X N ω ∂μ ∧
      (∫ ω, allMax X ω ∂μ) - (∫ ω, runningMax X N ω ∂μ) ≤
        (4 * Real.sqrt 2 / (1 - 1 / Real.sqrt 2)) *
          Real.sqrt (variance (X 0) μ) / Real.sqrt ((N:ℝ)+1) + 4/((N:ℝ)+1) := by
  sorry

end OMA.S_mo_294813

