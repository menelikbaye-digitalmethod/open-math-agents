import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real Set MeasureTheory Filter

/-!
# Exact parallel sideways displacement under differential-drive wheel bounds

Source: https://mathoverflow.net/questions/314558

The wheel box induces a weighted sum of translation and turning rates.
For a parallel lateral move, a heading-range projection gives a global
lower certificate attained by four saturated actions. The optimal
turning half-angle has a closed form.
-/

namespace OMA.S_mo_314558

noncomputable def sidewaysCost (b d α : ℝ) : ℝ :=
  4*b*α+d*(cos α / sin α)

noncomputable def bestHalfAngle (b d : ℝ) : ℝ :=
  arcsin (√(min (1/2) (d/(4*b))))

theorem main :
    (∀ v w : ℝ, max |v-w| |v+w| = |v|+|w|) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (v θ : Ω → ℝ) (m r d : ℝ), 0 < r → r ≤ π/4 → |m| ≤ r →
      (∀ᵐ t ∂μ, |θ t-m| ≤ r) → Integrable v μ → Measurable θ →
      (∫ t, v t*cos (θ t) ∂μ) = 0 → (∫ t, v t*sin (θ t) ∂μ) = d →
      d*(cos r/sin r) ≤ ∫ t, |v t| ∂μ) ∧
    (∀ b d : ℝ, 0 < b → 0 < d →
      0 < bestHalfAngle b d ∧ bestHalfAngle b d ≤ π/4 ∧
      ∀ α : ℝ, 0 < α → α ≤ π/4 →
        sidewaysCost b d (bestHalfAngle b d) ≤ sidewaysCost b d α) ∧
    (∀ d a : ℝ, 0 < d → 0 < a → a ≤ π/4 →
      ∃ v u : ℝ, v*cos (2*a)+u = 0 ∧ v*sin (2*a) = d ∧
        |v|+|u| = d*(cos a/sin a)) ∧
    (∀ V b d T turnVar length : ℝ, 0 < b → 0 < d →
      length+b*turnVar ≤ V*T →
      ((π ≤ turnVar ∧ d ≤ length) ∨
        ∃ a : ℝ, 0 < a ∧ a ≤ π/4 ∧ 4*a ≤ turnVar ∧ d*(cos a/sin a) ≤ length) →
      sidewaysCost b d (bestHalfAngle b d) ≤ V*T) := by
  sorry

end OMA.S_mo_314558
