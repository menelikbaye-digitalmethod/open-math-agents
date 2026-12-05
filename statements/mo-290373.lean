import Mathlib

/-!
# Reverse triangle inequality under a fourth-moment overlap control

Source: https://mathoverflow.net/questions/290373
Credit: @jaredwilder

READING CHOICES:
- The source asks for sufficient, not necessary, hypotheses for a quantitative reverse L1 triangle inequality for two normalized bounded functions. This theorem supplies an explicit nontrivial sufficient hypothesis.
- Work with a probability space, a special case of a finite-measure space, with measurable real functions. The question explicitly allows arbitrarily nice functions, and every real-valued instance is also a complex-valued instance.
- The uniform amplitude bound is |f|,|g| ≤ M, M>0. The prescribed L2 normalizations are kept exactly: integrals of f squared and g squared both equal one.
- The overlap control has the precise p=2 form from the question: integral of |f|^2 |g|^2 is at most θ<1. Since real squares remove signs, this is integral of (f*g)^2.
- All integrability follows from boundedness, measurability and finite total mass rather than being assumed separately.
- The explicit reverse triangle constant c=(1-θ)/(4*M^2) is strictly positive. It is sufficient but not claimed optimal.
- This answers the question by exhibiting a class of verifiable sufficient conditions; it does not claim the inequality under the L2 normalization alone, which is false when g=-f.
-/

namespace OMA.S_mo_290373

open MeasureTheory

/-- On a probability space, two measurable normalized L2 functions bounded by M
and with fourth-order overlap smaller than one satisfy a quantitative reverse
L1 triangle inequality with an explicit positive constant. -/
theorem main : ∀ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f g : α → ℝ) (M θ : ℝ),
    0 < M → 0 ≤ θ → θ < 1 → Measurable f → Measurable g →
    (∀ x, |f x| ≤ M) → (∀ x, |g x| ≤ M) →
    (∫ x, f x ^ 2 ∂μ) = 1 → (∫ x, g x ^ 2 ∂μ) = 1 →
    (∫ x, (f x * g x)^2 ∂μ) ≤ θ →
    ((1-θ)/(4*M^2)) * ((∫ x, |f x| ∂μ) + (∫ x, |g x| ∂μ)) ≤
      ∫ x, |f x + g x| ∂μ := by
  sorry

end OMA.S_mo_290373
