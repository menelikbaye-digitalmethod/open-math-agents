import Mathlib

/-! Source: https://mathoverflow.net/questions/278530 -/

namespace OMA.S_mo_278530

open MeasureTheory Filter
open scoped Topology

/-- The integral defined by uniform approximation with simple functions agrees with the Bochner integral. -/
theorem main : ∀ {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E]
      (μ : Measure α) [IsFiniteMeasure μ]
      (f : α → E) (s : ℕ → SimpleFunc α E),
    TendstoUniformly (fun n x => s n x) f atTop →
    Integrable f μ ∧
      Tendsto (fun n => (s n).integral μ) atTop (𝓝 (∫ x, f x ∂μ)) := by sorry

end OMA.S_mo_278530
