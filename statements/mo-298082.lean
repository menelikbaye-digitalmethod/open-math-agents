import Mathlib

namespace OMA.S_mo_298082

/-- Source: https://mathoverflow.net/questions/298082
The operator in the question annihilates constant functions. In fact this
holds for any additive metric measure space, every real exponent, and every
point: the second difference in the integrand is identically zero. This is
one inclusion in the proposed kernel characterization; the converse and
eigenvalue asymptotics are not proved. -/
theorem main : ∀ (X : Type) [AddGroup X] [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (x : X) (c exponent : ℝ),
    (∫ y, (((fun _ : X => c) (x+y) + (fun _ : X => c) (x-y) -
      2 * (fun _ : X => c) x) / (dist x y) ^ exponent) ∂μ) = 0 := by
  sorry

end OMA.S_mo_298082