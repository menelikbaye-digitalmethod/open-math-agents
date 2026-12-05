import Mathlib

/-!
# The uniform integrability of exponential of Poisson process

Source: https://mathoverflow.net/questions/181878
Credit: @artnoage

The question: for a Poisson process `N_t` with intensity `lam > 0`, the process
`X_t = exp (N_t - lam * t * (e - 1))` is a martingale; is it uniformly integrable
(as a family indexed by all times `t ≥ 0`)?

Modelling choices. Uniform integrability of the family `(X_t)_{t ≥ 0}` only depends on the
one-dimensional marginals, so we state it for an arbitrary family `N : ℝ≥0 → Ω → ℕ` of
random variables on a probability space such that each `N t` has the Poisson law of mean
`lam * t` (`ProbabilityTheory.poissonMeasure`). Every Poisson process satisfies this, so the
claim for such families contains the claim for Poisson processes. Uniform integrability is
Mathlib's `MeasureTheory.UniformIntegrable` with `p = 1`. The source asks whether this holds;
`main` states the positive claim (the true answer is no).
-/

namespace OMA.S_mo_181878

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : NNReal), 0 < lam → ∀ N : NNReal → Ω → ℕ, (∀ t, Measurable (N t)) →
    (∀ t, μ.map (N t) = poissonMeasure (lam * t)) →
    UniformIntegrable (fun (t : NNReal) (ω : Ω) =>
      Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) 1 μ := by
  sorry

end OMA.S_mo_181878
