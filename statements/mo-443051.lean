import Mathlib

/-! # Segal's axioms for CFT
Source: https://mathoverflow.net/questions/443051

For the standard classical sigma-model action, use the product angle/time frame on
`S¹ × [0,t]`. The coefficients `a,b,c` describe a positive definite representative
of the worldsheet conformal structure. The coefficients `p,q,r` are those of the
pullback target metric (squared lengths and mixed inner product of the two
partial derivatives). We allow arbitrary such coefficients in the calculation.
The integrands are `½ tr(g⁻¹ σ*G) √det g`, expressed in the product frame.
The reference measure is arbitrary, in particular the product angle/time measure
restricted to the cylinder. Multiplying the metric by a positive function `f`
does not change this action. This concerns the classical action, not existence
of a path-integral measure or conformal invariance of its quantization.
-/
namespace OMA.S_mo_443051

open MeasureTheory

theorem main :
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
      (a b c p q r f : X → ℝ),
      (∀ x, 0 < a x * c x - b x ^ 2) → (∀ x, 0 < f x) →
      (∫ x, (f x * c x * p x - 2 * (f x * b x) * q x + f x * a x * r x) /
        (2 * ((f x * a x) * (f x * c x) - (f x * b x) ^ 2)) *
        Real.sqrt ((f x * a x) * (f x * c x) - (f x * b x) ^ 2) ∂μ) =
      (∫ x, (c x * p x - 2 * b x * q x + a x * r x) /
        (2 * (a x * c x - b x ^ 2)) * Real.sqrt (a x * c x - b x ^ 2) ∂μ) := by
  sorry

end OMA.S_mo_443051
