import Mathlib

/-!
# Fourier-Stieltjes transforms and functions in L^p cap L^infty

Source: https://mathoverflow.net/questions/163438

For a bounded complex Borel measure `μ` on `ℝ`, its Fourier-Stieltjes transform is
`μ̂(y) = ∫_{ℝ} exp (-2π i x y) dμ(x)`. For `1 ≤ p ≤ ∞`, define
`X_p = {f ∈ L^p(ℝ) ∩ L^∞(ℝ) : f̂ ∈ L^p(ℝ) ∩ L^∞(ℝ)}`,
and let `B(ℝ)` be the algebra of Fourier-Stieltjes transforms of bounded complex Borel measures
on `ℝ`. The question asks whether `X_p ⊆ B(ℝ)` for some `1 < p ≤ ∞`, or whether counterexamples
exist.

We formalize the disproof for every `p ∈ (1, ∞]` (`1 < p` in `ℝ≥0∞`): for every such `p`,
there exists `f : ℝ → ℂ` with `f ∈ L^p(ℝ) ∩ L^∞(ℝ)` and `f̂ ∈ L^p(ℝ) ∩ L^∞(ℝ)` such that
`f ∉ B(ℝ)`.

## Encoding

* A bounded complex Borel measure on `ℝ` is formalized as `μ : MeasureTheory.ComplexMeasure ℝ`
  (whose total variation `μ.variation` is a finite measure).
* The Fourier-Stieltjes transform `fourierStieltjes μ y` is
  `∫ᵛ x, (Real.fourierChar (-x * y) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]`.
* The Fourier transform `f̂` of `f` is Mathlib's `Real.fourier f` (denoted `𝓕 f`).
-/

namespace OMA.S_mo_163438

section

open MeasureTheory
open scoped ENNReal VectorMeasure FourierTransform

/-- The Fourier-Stieltjes transform of a complex Borel measure `μ` on `ℝ`. -/
noncomputable def fourierStieltjes (μ : ComplexMeasure ℝ) (y : ℝ) : ℂ :=
  ∫ᵛ x, (Real.fourierChar (-x * y) : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- For every `p ∈ (1, ∞]`, there exists `f : ℝ → ℂ` with `f ∈ L^p(ℝ) ∩ L^∞(ℝ)` and
`f̂ ∈ L^p(ℝ) ∩ L^∞(ℝ)` that is not the Fourier-Stieltjes transform of any complex Borel
measure on `ℝ`. -/
theorem main :
    ∀ p : ℝ≥0∞, 1 < p →
      ∃ f : ℝ → ℂ,
        MemLp f p volume ∧
        MemLp f ⊤ volume ∧
        MemLp (𝓕 f) p volume ∧
        MemLp (𝓕 f) ⊤ volume ∧
        ¬ ∃ μ : ComplexMeasure ℝ, fourierStieltjes μ = f := by
  sorry

end

end OMA.S_mo_163438
