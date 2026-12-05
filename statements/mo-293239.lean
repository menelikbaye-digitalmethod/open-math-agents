import Mathlib

/-!
# MathOverflow 293239

Source: https://mathoverflow.net/questions/293239

Let `f : ℝ → ℝ` be a bounded `L¹` function that is piecewise smooth, where the
boundaries of the pieces have no accumulation point (the function need not be
continuous). With `f̂(ξ) = ∫ f(t) e^{-2πiξt} dt = A_ξ e^{iφ_ξ}`, is it true that for
almost every `t` the limit
`lim_{R → ∞} ∫_0^R Im (f̂(ξ) e^{2πiξt}) dξ = lim_{R → ∞} ∫_0^R A_ξ sin(2πξt + φ_ξ) dξ`
exists and is finite?

Translation choices.
* The Fourier transform is Mathlib's `𝓕` on `ℝ`, which is exactly
  `𝓕 g ξ = ∫ t, exp(-2πiξt) g t` (see `Real.fourier_real_eq_integral_exp_smul`),
  applied to `f` viewed as a complex-valued function.
* Since `f̂(ξ) e^{2πiξt} = A_ξ e^{i(2πξt + φ_ξ)}`, its imaginary part is
  `A_ξ sin(2πξt + φ_ξ)`, so we state the limit with the imaginary part.
* Piecewise smooth: there is a set `S` of breakpoints with only finitely many
  points in each bounded interval `[a, b]` (equivalently, `S` has no accumulation
  point in `ℝ`), and `f` is `C^∞` on the open set `ℝ \ S`, i.e. on each piece.
  No condition at the breakpoints themselves is imposed (this is, if anything,
  more general than the usual notion, which also asks for one-sided limits).
* Bounded: `|f x| ≤ M` for all `x`; integrable: Lebesgue integrable on `ℝ`.
* The answer is affirmative; `main` asserts that for almost every `t` there is a
  finite real `L` with the partial integrals tending to `L` as `R → ∞`.
  (The follow-up question about the Hilbert transform is not part of this
  statement.)
-/

open MeasureTheory Filter Topology FourierTransform

namespace OMA.S_mo_293239

/-- `f` is piecewise smooth: smooth off a set of breakpoints that has only finitely
many points in every bounded closed interval. -/
def PiecewiseSmooth (f : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, (∀ a b : ℝ, (S ∩ Set.Icc a b).Finite) ∧ ContDiffOn ℝ (⊤ : ℕ∞) f Sᶜ

theorem main : ∀ f : ℝ → ℝ, (∃ M : ℝ, ∀ x, |f x| ≤ M) → Integrable f → PiecewiseSmooth f →
    ∀ᵐ t : ℝ, ∃ L : ℝ, Tendsto
      (fun R : ℝ => ∫ ξ in (0 : ℝ)..R,
        (𝓕 (fun x => (f x : ℂ)) ξ * Complex.exp (2 * Real.pi * ξ * t * Complex.I)).im)
      atTop (𝓝 L) := by sorry

end OMA.S_mo_293239
