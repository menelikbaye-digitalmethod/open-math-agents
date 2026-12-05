import Mathlib

/-!
# Sobolev inequalities and Wiener algebra

Source: https://mathoverflow.net/questions/480236

The question asks whether, for `d >= 3` and a locally integrable function `f : R^d -> C` with
`grad f in L^2(R^d)` and `lim_{|x| -> inf} f(x) = 0`, the Fourier transform `fHat` must lie in
`L^{2d/(d+2)}(R^d)`.

We formalize the conjectured implication on `EuclideanSpace ℝ (Fin d)` using the tempered
distributional Fourier transform pairing `∫ x, (𝓕 φ) x * f x = ∫ ξ, φ ξ * fHat ξ` against all
Schwartz test functions `φ`, and taking `ContDiff ℝ 1 f` so `fderiv ℝ f` is the classical
differential everywhere (a refutation on `C^1` functions refutes the broader claim).
-/

namespace OMA.S_mo_480236

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology ENNReal

/-- Whether `f -> 0` at infinity and `∇ f ∈ L^2(ℝ^d)` imply `f̂ ∈ L^{2d/(d+2)}(ℝ^d)` for `d ≥ 3`. -/
theorem main :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (f fHat : EuclideanSpace ℝ (Fin d) → ℂ),
        ContDiff ℝ 1 f →
        Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) →
        MemLp (fderiv ℝ f) 2 volume →
        Measurable fHat →
        (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          Integrable (fun x => φ x * f x) ∧
          Integrable (fun ξ => φ ξ * fHat ξ) ∧
          ∫ x, (𝓕 φ) x * f x = ∫ ξ, φ ξ * fHat ξ) →
        MemLp fHat (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) + 2))) volume := by
  sorry

end OMA.S_mo_480236
