import Mathlib
/-! # Legendre expansion of a ratio of PDFs
Source: https://mathoverflow.net/questions/271268
The proposed expansion is not guaranteed even to have its degree-zero coefficient:
positive probability densities on the sampling interval need not have an integrable ratio.
-/
namespace OMA.S_mo_271268
open MeasureTheory Set
theorem main : ¬ (∀ f g : ℝ → ℝ,
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) →
    (∀ x ∈ Icc (-1 : ℝ) 1, 0 < g x) →
    IntegrableOn f (Icc (-1 : ℝ) 1) →
    IntegrableOn g (Icc (-1 : ℝ) 1) →
    (∫ x in Icc (-1 : ℝ) 1, f x) = 1 →
    (∫ x in Icc (-1 : ℝ) 1, g x) = 1 →
    IntegrableOn (fun x => f x / g x) (Icc (-1 : ℝ) 1)) := by sorry
end OMA.S_mo_271268
