import Mathlib

/-!
# Expectation of the time t standard brownian motion stopped at itself's square

Source: https://mathoverflow.net/questions/144585
Credit: @oyvindar

The question (MathOverflow 144585): for a one-dimensional standard Brownian motion `W` on a
probability space with probability `Q`, compute `E[W_{(W_t)^2}]`, where `W_{(W_t)^2}` is the
random variable `ω ↦ W_{(W_t(ω))^2}(ω)`. The only answer (score 2) shows, by the symmetry
`W ↦ -W`, that the expectation is `0`. This file states that answer.

Modelling choices:
* `W : ℝ≥0 → Ω → ℝ` is a standard Brownian motion in the sense of Mathlib's `IsBrownianReal`:
  the finite-dimensional laws of Brownian motion started at `0`, and almost surely continuous
  paths. The filtration of the source plays no role in the quantity asked for, so it is not
  part of the statement.
* `t : ℝ≥0` is arbitrary. The random time `(W_t)^2` is passed to `W` as the element
  `⟨W t ω ^ 2, sq_nonneg _⟩` of `ℝ≥0`.
* `E` is the Bochner integral with respect to the probability measure `P`. The Bochner integral
  of a non-integrable function is `0` by convention, so the statement also asserts that
  `ω ↦ W_{(W_t(ω))^2}(ω)` is integrable: `0` is then the genuine expectation.
-/

namespace OMA.S_mo_144585

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → ∀ t : ℝ≥0,
      Integrable (fun ω => W ⟨W t ω ^ 2, sq_nonneg _⟩ ω) P ∧
      ∫ ω, W ⟨W t ω ^ 2, sq_nonneg _⟩ ω ∂P = 0 := by
  sorry

end OMA.S_mo_144585
