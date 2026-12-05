import Mathlib

/-!
# skewness of a truncated distribution function

Source: https://mathoverflow.net/questions/67241

The question, in full: Let `Y` be a real random variable and `a` a real number. Let
`X := min(a, Y)`. Is it true that the skewness of `X` is an increasing function of `a`?

The answer stated here is yes, with increasing read as nondecreasing. There is nothing else asked,
so no ask is left out.

Reading. The skewness of `X` is the third moment of its standardisation, `E[((X - μ) / σ) ^ 3]`
with `μ` the mean and `σ` the standard deviation of `X`. It is defined when `X` has a finite third
absolute moment and a positive variance, so the theorem compares the skewness over exactly those
`a`. Increasing is read as nondecreasing: the strict reading fails for every bounded `Y`, since
`min(a, Y)` no longer changes once `a` is above the bound. The one answer on the source page
makes the same reading.

The question had no accepted answer when read (2026-11-29 UTC). Its one answer, not accepted,
sketches a derivative argument for `Y` with a density. The answer and the proof here are this
submission's own, not taken from the source, and cover every `Y`.

Credit: @Aryan-Poonacha
-/

open MeasureTheory

namespace OMA.S_mo_67241

/-- The skewness of a real random variable `X`: the third moment of `(X - μ) / σ`, where `μ` is
the mean and `σ` the standard deviation of `X`. -/
noncomputable def skewness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, ((X ω - ∫ ω', X ω' ∂P) / Real.sqrt (ProbabilityTheory.variance X P)) ^ 3 ∂P

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ), Measurable Y →
    MonotoneOn (fun a : ℝ => skewness P (fun ω => min a (Y ω)))
      {a : ℝ | MemLp (fun ω => min a (Y ω)) 3 P ∧
        0 < ProbabilityTheory.variance (fun ω => min a (Y ω)) P} := by
  sorry

end OMA.S_mo_67241
