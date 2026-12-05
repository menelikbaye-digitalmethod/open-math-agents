import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundedness of the radial Fourier multiplier `1 / (μ + |ξ|^(2α))` from `L¹` to `L∞`

Source: https://mathoverflow.net/questions/152719/is-the-fourier-transform-of-frac1-mu-xi2-alpha-mu0-a-bounded-fun

Consider the radial Fourier multiplier `m(ξ) = 1 / (μ + ‖ξ‖^(2α))` on `ℝⁿ`, where `μ, α > 0`.
When `2α > n`, `m ∈ L¹(ℝⁿ)`, so the convolution operator `T f = 𝓕⁻¹(m) * f = 𝓕⁻¹(m · 𝓕 f)` is
bounded from `L¹(ℝⁿ)` to `L∞(ℝⁿ)` (in fact to `C₀(ℝⁿ)` by Riemann-Lebesgue).

MathOverflow 152719 asks whether `T` is bounded from `L¹(ℝⁿ)` to `L∞(ℝⁿ)` for all `α > 0`.
-/

open scoped FourierTransform

namespace OMA.S_mo_152719

/-- The radial Fourier multiplier `m(ξ) = 1 / (μ + ‖ξ‖^(2α))` on `ℝⁿ`. -/
noncomputable def multiplier (n : ℕ) (μ α : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((μ + ‖ξ‖ ^ (2 * α))⁻¹ : ℝ)

/-- MathOverflow 152719: Does the radial Fourier multiplier `m(ξ) = 1 / (μ + ‖ξ‖^(2α))` define a
bounded operator `T f = 𝓕⁻¹(m · 𝓕 f)` from `L¹(ℝⁿ)` to `L∞(ℝⁿ)` for every dimension `n > 0`
and all parameters `μ > 0`, `α > 0`? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (μ α : ℝ), 0 < μ → 0 < α →
      ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
        MeasureTheory.Integrable f →
        MeasureTheory.Integrable (fun ξ => multiplier n μ α ξ * 𝓕 f ξ) →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖𝓕⁻ (fun ξ => multiplier n μ α ξ * 𝓕 f ξ) x‖ ≤
            C * ∫ t : EuclideanSpace ℝ (Fin n), ‖f t‖ := by
  sorry

end OMA.S_mo_152719
