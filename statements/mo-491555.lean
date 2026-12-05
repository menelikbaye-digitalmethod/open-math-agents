import Mathlib

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace OMA.S_mo_491555

noncomputable def sampleMean {n : ℕ} (values : Fin n → ℝ) : ℝ :=
  (∑ i, values i) / n

noncomputable def sampleVariance {n : ℕ} (values : Fin n → ℝ) : ℝ :=
  (∑ i, (values i - sampleMean values) ^ 2) / ((n : ℝ) - 1)

noncomputable def studentized {n : ℕ} (values : Fin n → ℝ) : ℝ :=
  Real.sqrt n * sampleMean values / Real.sqrt (sampleVariance values)

noncomputable abbrev observationMeasurable (ν : Measure ℝ) : MeasurableSpace (Lp ℝ 2 ν) :=
  borel _

/--
https://mathoverflow.net/questions/491555

For independent, identically distributed mean-zero L² observations, is the
pointwise Studentized sample mean an L² function with probability one? The
sampling space has a probability measure. The spatial domain is a measurable
set T with restricted Lebesgue measure. Independent sampling, identical laws,
and Bochner mean zero are imposed on the L² classes of the trajectories.
The statistic uses the sample variance with denominator n - 1 at each point.
Lean's division is total at zero. The counterexample takes place where the
sample variance is positive almost everywhere on T.

The author answered this in the negative in an edit to the question.
Credit: @mjkang-estrella
-/
theorem main :
    ∀ (n : ℕ) (hn : 2 ≤ n) (T : Set ℝ), MeasurableSet T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → ℝ → ℝ) (hX : ∀ i ω, MemLp (X i ω) 2 (volume.restrict T)),
      letI := observationMeasurable (volume.restrict T)
      let samples : Fin n → Ω → Lp ℝ 2 (volume.restrict T) :=
        fun i ω => (hX i ω).toLp (X i ω)
      iIndepFun samples μ →
      (∀ i, IdentDistrib (samples i) (samples ⟨0, by omega⟩) μ μ) →
      (∀ i, Integrable (samples i) μ ∧ (∫ ω, samples i ω ∂μ) = 0) →
      ∀ᵐ ω ∂μ, MemLp (fun t => studentized (fun i => X i ω t)) 2 (volume.restrict T) := by
  sorry

end OMA.S_mo_491555
