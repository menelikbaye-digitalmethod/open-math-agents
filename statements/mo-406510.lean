import Mathlib

namespace OMA.S_mo_406510

/-- The p = 1 integral from the question in dimension one: the trace of a
    1 × 1 complex unitary matrix has norm one, so its integral is one for
    every probability measure on U(1), including normalized Haar measure.
    Source: https://mathoverflow.net/questions/406510
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ [MeasurableSpace (Matrix.unitaryGroup (Fin 1) ℂ)] (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin 1) ℂ)),
    MeasureTheory.IsProbabilityMeasure μ →
    (∫ U, ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ ∂μ) = 1 := by
  sorry

end OMA.S_mo_406510