import Mathlib.Analysis.Fourier.AddCircle

/-!
# For which Lie groups is the convolution of any two nonzero integrable compactly supported functions nonzero?

Source: https://mathoverflow.net/questions/21453 (2010).
Credit: @yhay81

The question considers, for a Lie group `G` with Haar measure and `p ≥ 1`, the property
(T1): if `f, g ∈ Lᵖ(G)` are nonzero and compactly supported, then `f * g` is nonzero. It states
that (T1) holds for `ℝⁿ` but fails for `ℝⁿ × 𝕋ᵐ` with `m > 0`, with a bracketed counterexample
(`f` the indicator of `K × 𝕋ᵐ`, and `g(x, y) = f(x, y) h(y)` with `∫ h = 0`).

The simplest case of that counterexample, `G = 𝕋 = ℝ / Tℤ` (`n = 0`, `m = 1`), is stated here:
there are continuous `f, g : AddCircle T → ℂ`, both in `Lᵖ` for every `p` and neither almost
everywhere zero (compact support is automatic, `G` being compact), whose convolution
`(f * g)(x) = ∫ f(t) g(x - t) dt` vanishes at every `x`. The measure is the Haar measure
`volume` of `AddCircle T`.

Not stated here: the general case `ℝⁿ × 𝕋ᵐ`, the property (T2), and the question (which Lie
groups have (T1) or (T2)).
-/

namespace OMA.S_mo_21453

open MeasureTheory

/-- On the circle, two continuous functions that are not almost everywhere zero can have
identically zero convolution. -/
theorem main :
    ∀ (T : ℝ) [Fact (0 < T)], ∃ f g : AddCircle T → ℂ,
      Continuous f ∧ Continuous g ∧ (∀ p : ENNReal, MemLp f p ∧ MemLp g p) ∧
      ¬ (f =ᵐ[volume] 0) ∧ ¬ (g =ᵐ[volume] 0) ∧
      ∀ x : AddCircle T, ∫ t, f t * g (x - t) = 0 := by
  sorry

end OMA.S_mo_21453
