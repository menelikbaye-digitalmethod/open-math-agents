import Mathlib

/-!
# Finding a condition for an inequality

Source: https://mathoverflow.net/questions/506122
Credit: @JeremyDevs

Question (MathOverflow 506122). Let `𝔻` be the unit disk. Find sufficient (and, if possible,
necessary) conditions on a weight `μ : 𝔻 → (0, +∞)` for which there is a constant `δ > 0` such
that for every analytic `h₁` on `𝔻` there is an analytic `h₂` on `𝔻` with
`2 Re ∫_𝔻 h₁ conj(h₂) ≥ δ ∫_𝔻 |h₁|² μ + ∫_𝔻 |h₂|² / μ`.

The answer gives the sufficient condition that `μ` is bounded above and below by positive
constants: if `0 < a ≤ μ ≤ b`, take `δ = a / b` and `h₂ = a h₁`. `main` states this sufficient
condition (for measurable weights, as needed for the integrals to make sense).

Conventions:
* `𝔻` is `Metric.ball (0 : ℂ) 1` with Lebesgue measure `volume` on `ℂ`; integrals are Bochner
  integrals over `𝔻` (an integral of a non-integrable function is `0` by convention, and the
  statement holds with this convention too).
* Analytic on `𝔻` is `DifferentiableOn ℂ · 𝔻` (equivalent to analyticity on the open disk).
* The weight is a measurable `μ : ℂ → ℝ` with `a ≤ μ z ≤ b` for `z ∈ 𝔻`, where `0 < a`; its values
  outside `𝔻` play no role.
* `|h|²` is `‖h z‖ ^ 2`, `conj` is complex conjugation, `Re` is `Complex.re`.
* The constant `δ` is chosen before `h₁`, as in the question.
-/

namespace OMA.S_mo_506122

open MeasureTheory ComplexConjugate

/-- A weight bounded above and below by positive constants has the required property. -/
theorem main : ∀ μ : ℂ → ℝ, Measurable μ → ∀ a b : ℝ, 0 < a →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, a ≤ μ z ∧ μ z ≤ b) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h₁ : ℂ → ℂ, DifferentiableOn ℂ h₁ (Metric.ball 0 1) →
      ∃ h₂ : ℂ → ℂ, DifferentiableOn ℂ h₂ (Metric.ball 0 1) ∧
        δ * (∫ z in Metric.ball (0 : ℂ) 1, ‖h₁ z‖ ^ 2 * μ z) +
            (∫ z in Metric.ball (0 : ℂ) 1, ‖h₂ z‖ ^ 2 / μ z) ≤
          2 * (∫ z in Metric.ball (0 : ℂ) 1, h₁ z * conj (h₂ z)).re := by
  sorry

end OMA.S_mo_506122
