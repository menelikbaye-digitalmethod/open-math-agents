import Mathlib

namespace OMA.S_mo_412961

open MeasureTheory
open scoped ContDiff FourierTransform

/-- The homogeneous Fourier multiplier `D_x^s` of order `s` on `ℝ`, given by
`(D_x^s f)(x) = 𝓕⁻¹ (ξ ↦ |ξ|^s • 𝓕 f ξ) x`. -/
noncomputable def rieszDeriv (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : ℝ => ((|ξ| ^ s : ℝ) : ℂ) * 𝓕 f ξ) x

/-- MathOverflow #412961 (Regularity of `|u|^α` when `u` is Schwartz):
For `0 < α < 1`, `1 < p < ∞` with `1 ≤ α * p`, does the endpoint fractional chain rule estimate
`‖D_x^α (F ∘ u)‖_{L^p(ℝ)} ≤ C ‖D_x^1 u‖_{L^{α p}(ℝ)}^α` hold for smooth globally `α`-Hölder
functions `F : ℂ → ℂ` with `F 0 = 0` and `[F]_{C^{0,α}} ≤ 1` and compactly supported smooth
functions `u : ℝ → ℂ`? -/
theorem main :
    ∃ (α p C : ℝ),
      0 < α ∧ α < 1 ∧ 1 < p ∧ 1 ≤ α * p ∧ 0 < C ∧
      ∀ (F : ℂ → ℂ),
        ContDiff ℝ ∞ F →
        F 0 = 0 →
        (∀ z w : ℂ, ‖F z - F w‖ ≤ ‖z - w‖ ^ α) →
        ∀ (u : ℝ → ℂ),
          ContDiff ℝ ∞ u →
          HasCompactSupport u →
          eLpNorm (rieszDeriv α (F ∘ u)) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * (eLpNorm (rieszDeriv 1 u) (ENNReal.ofReal (α * p)) volume) ^ α := by
  sorry

end OMA.S_mo_412961
