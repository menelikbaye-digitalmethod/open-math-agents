import Mathlib

/-!
# Holomorphic extension of the Fourier transform of a measure

Source: https://mathoverflow.net/questions/452549
Credit: @joaonevess

The question, quoted: If an entire holomorphic function `f(z)` is given by the analytic
continuation of `f(x) = ∫_ℝ e^{-ixξ} dμ(ξ)` with a finite Borel measure `μ` on `ℝ`, then
`g(x) := ∫_{ℝ≥0} e^{-ixξ} dμ(ξ)` extends holomorphically to an entire function?

The answer settled here: yes. The posted answer argues that `g` continues holomorphically to the
lower half plane, continuously up to the real axis; that `g = f - ∫_{(-∞,0)} e^{-ixξ} dμ(ξ)`
continues the same way to the upper half plane; and that the resulting function, continuous on
`ℂ` and holomorphic off the real axis, is entire by Morera's theorem.

How the notions are read:
* `μ` is a finite measure on the Borel sets of `ℝ` (`Measure ℝ` with `IsFiniteMeasure μ`).
* `f` is entire (`Differentiable ℂ f`) and is the analytic continuation of the Fourier transform
  of `μ`: for every real `x`, `f x = ∫ ξ, exp (-i x ξ) dμ(ξ)`.
* `ℝ≥0` is the half line `[0, ∞)` (`Set.Ici 0`).
* `g` extends holomorphically to an entire function: there is an entire `G : ℂ → ℂ` that agrees
  with `g` at every real point.
-/

namespace OMA.S_mo_452549

open MeasureTheory

theorem main : ∀ (μ : Measure ℝ), IsFiniteMeasure μ →
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ x : ℝ, f x = ∫ ξ, Complex.exp (-Complex.I * x * ξ) ∂μ) →
      ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
        ∀ x : ℝ, G x = ∫ ξ in Set.Ici (0:ℝ), Complex.exp (-Complex.I * x * ξ) ∂μ := by
  sorry

end OMA.S_mo_452549
