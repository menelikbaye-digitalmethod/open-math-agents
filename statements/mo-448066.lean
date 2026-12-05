import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Matrix Bernstein inequality: from tail probability to expectation

Source: https://mathoverflow.net/questions/448066
Credit: @CydeWeys

Given a nonnegative random variable `Y` (representing the spectral norm `‖∑ X_i‖` of a sum of
independent, mean-zero, bounded `n × n` symmetric random matrices with `‖X_i‖ ≤ K` a.s. and
matrix variance parameter `σ² = ‖∑ 𝔼[X_i²]‖`) satisfying the Matrix Bernstein tail bound
`P(Y ≥ t) ≤ 2 n exp(-t² / (σ² + K t / 3))` for all `t ≥ 0`, deduce the expectation bound
`𝔼[Y] ≲ σ √(1 + log n) + K (1 + log n)` (Vershynin, High-Dimensional Probability, Ex. 5.4.11).

Conventions:
* The source title makes clear that the target inequality bounds the expectation `𝔼[Y]`, and `≲`
  denotes an absolute constant `C > 0` independent of `(Ω, P, Y, n, σ, K)`.
* We assume `1 ≤ n`, `0 ≤ σ`, `0 ≤ K`, and `0 < σ ∨ 0 < K` so that the denominator
  `σ² + K t / 3` is strictly positive for all `t > 0` (excluding the degenerate `σ = K = 0` case
  where division by zero in Lean would make the tail inequality vacuous).
-/

open MeasureTheory

namespace OMA.S_mo_448066

/-- Tail-to-expectation bound for the Matrix Bernstein inequality: there exists an absolute
constant `C > 0` such that any nonnegative a.e.-measurable random variable `Y` on a probability
space satisfying the Matrix Bernstein tail inequality is integrable and has expectation bounded
by `C * (σ * √(1 + log n) + K * (1 + log n))`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ) (n : ℕ) (σ K : ℝ),
        1 ≤ n → 0 ≤ σ → 0 ≤ K → (0 < σ ∨ 0 < K) →
        AEMeasurable Y P → (∀ᵐ ω ∂P, 0 ≤ Y ω) →
        (∀ t : ℝ, 0 ≤ t →
          (P {ω | t ≤ Y ω}).toReal ≤
            2 * (n : ℝ) * Real.exp (-(t ^ 2) / (σ ^ 2 + K * t / 3))) →
        Integrable Y P ∧
          ∫ ω, Y ω ∂P ≤
            C * (σ * Real.sqrt (1 + Real.log n) + K * (1 + Real.log n)) := by
  sorry

end OMA.S_mo_448066
