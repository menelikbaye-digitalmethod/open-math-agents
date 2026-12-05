import Mathlib

/-!
# Failure of endpoint exponential decay for a Fourier transform analytic in a strip

Source: https://mathoverflow.net/questions/133632

The question asks whether the constants in the subcritical exponential decay estimate
from Reed and Simon, Theorem IX.14, can diverge as the exponent approaches the width
of the strip of analyticity.

Formalization notes
* The claim is existential. An integrable continuous function gives a tempered
  distribution by integration, so such a witness suffices to answer the question.
* The Fourier transform uses angular frequency and the kernel `exp (-i ξ x)`.
  The continuation is complex differentiable on the open strip, hence analytic there.
* Each horizontal slice is absolutely integrable. The integrals of its absolute
  value are bounded uniformly on each strictly smaller strip.
* Failure of any endpoint bound is equivalent to unboundedness of the necessary
  constants as the subcritical exponent tends to the endpoint, by pointwise limits.
-/

open MeasureTheory

namespace OMA.S_mo_133632

theorem main :
    ∃ (a : ℝ) (f : ℝ → ℂ) (F : ℂ → ℂ),
      0 < a ∧ Continuous f ∧ Integrable f ∧
      (∀ ξ : ℝ, F ξ = ∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * f x) ∧
      DifferentiableOn ℂ F {z : ℂ | |z.im| < a} ∧
      (∀ η : ℝ, |η| < a → Integrable (fun ξ : ℝ => F ((ξ : ℂ) + η * Complex.I))) ∧
      (∀ b : ℝ, 0 < b → b < a → ∃ M : ℝ, ∀ η : ℝ, |η| < b →
        (∫ ξ : ℝ, ‖F ((ξ : ℂ) + η * Complex.I)‖) ≤ M) ∧
      ¬ (∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) := by
  sorry

end OMA.S_mo_133632
