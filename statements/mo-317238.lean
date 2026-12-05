import Mathlib

/-!
# Counterexample in Kolmogorov theorem about existence of almost surely continuous modification

Source: https://mathoverflow.net/questions/317238 (Emerald, 9 December 2018)
Credit: @sobrien032

Question (MathOverflow 317238). “What if we take a process
$\{\xi_t=e^{w_t^3}, t\in[0,T]\}$, where $w_t$ is  standard wiener process.
How can I show nonexistence of $\mathbb{E}[|\xi_t-\xi_s|^a]$ for any $a$?”

`main` states that every positive real moment of the absolute increment is infinite
at every pair of distinct times in the interval.

Conventions:
* A standard real Wiener process on the probability space `(Ω, P)` is represented by
  Mathlib's `ProbabilityTheory.IsBrownianReal W P`. The process is restricted to
  `[0,T]` by taking `T, s, t : ℝ≥0` and requiring `s ≤ T` and `t ≤ T`.
* The exponent `a` is a positive real, as in the preceding Kolmogorov condition.
  The absolute difference is raised to `a` using `Real.rpow`. Nonexistence as a
  finite expectation is expressed by equality to `∞` of the extended nonnegative
  integral. At coincident times the increment is zero and its positive moment is
  zero. At `T = 0` the distinct-time assertion is vacuous.
* The preceding continuity theorem provides context for the question. The quoted
  request for a demonstration is expressed as the moment-divergence assertion.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_317238

/-- The transformed Wiener process has infinite positive increment moments at distinct times. -/
theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ (T s t : ℝ≥0), s ≤ T → t ≤ T → s ≠ t → ∀ a : ℝ, 0 < a →
      (∫⁻ ω, ENNReal.ofReal
        (Real.rpow |Real.exp (W t ω ^ 3) - Real.exp (W s ω ^ 3)| a) ∂P) = ∞ := by
  sorry

end OMA.S_mo_317238
