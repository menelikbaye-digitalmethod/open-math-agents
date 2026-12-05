import Mathlib

/-!
# Taylor approximation of a function of a random variable

Source: https://mathoverflow.net/questions/73015
Credit: @harryxo

The question asks how to bound the error when the expectation of a smooth function of a
random variable is approximated by the expectation of its quadratic Taylor polynomial
about the mean. Mark Meckes suggests controlling the error by a bound on the third
derivative and an absolute third moment.

Formalization notes:
* The random variable is real valued on an arbitrary probability space. The hypothesis
  `MemLp X 3 μ` expresses finiteness of its third absolute moment.
* `quadraticTaylor g m x` is the Taylor polynomial about the mean `m`, including the
  quadratic term as the question author specifies in a comment.
* The derivative bound `M` is required on the segment between the mean and the
  sampled value almost surely. A uniform bound on the whole real line also suffices.
* The answer in `main` uses the third absolute central moment, since the expansion
  is centered at the mean. The factor `1 / 6` comes from the Taylor remainder.
-/

namespace OMA.S_mo_73015

open MeasureTheory

noncomputable def quadraticTaylor (g : ℝ → ℝ) (m x : ℝ) : ℝ :=
  g m + deriv g m * (x - m) + iteratedDeriv 2 g m / 2 * (x - m) ^ 2

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ), MemLp X 3 μ → ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → ∀ M : ℝ,
    (∀ᵐ ω ∂μ, ∀ t ∈ Set.uIcc (∫ z, X z ∂μ) (X ω), |iteratedDeriv 3 g t| ≤ M) →
    let m := ∫ z, X z ∂μ
    |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)| ≤
      M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := by
  sorry

end OMA.S_mo_73015
