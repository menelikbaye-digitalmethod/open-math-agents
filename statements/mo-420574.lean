import Mathlib

/-!
The question asks whether the Radon–Nikodym derivative dμ/dν, used to define the Kullback–Leibler
divergence, extends to vector-valued measures. This file states the scalar Radon–Nikodym theorem it
would extend: if μ is absolutely continuous with respect to ν and both are σ-finite, then
μ = (dμ/dν) · ν.

Source: https://mathoverflow.net/questions/420574
-/

namespace OMA.S_mo_420574

open MeasureTheory

/-- The Radon–Nikodym theorem. -/
theorem main : ∀ (α : Type) [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν],
    μ.AbsolutelyContinuous ν → ν.withDensity (μ.rnDeriv ν) = μ := by
  sorry

end OMA.S_mo_420574
