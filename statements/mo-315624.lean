import Mathlib

/-!
The question asks for a geometric picture of the Lebesgue-Radon-Nikodym theorem. This file states
the Radon-Nikodym part on ℝ: if μ is finite, ν is σ-finite and μ ≪ ν, then μ is ν with density
dμ/dν.

Source: https://mathoverflow.net/questions/315624
-/

namespace OMA.S_mo_315624

open MeasureTheory

/-- Radon-Nikodym: a finite μ ≪ ν (ν σ-finite) equals ν with density dμ/dν. -/
theorem main : ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [SigmaFinite ν], μ ≪ ν →
    ν.withDensity (μ.rnDeriv ν) = μ := by
  sorry

end OMA.S_mo_315624
