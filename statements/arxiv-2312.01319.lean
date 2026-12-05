import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Set.Finite.Basic

namespace OMA.S_arxiv_2312_01319

-- arXiv:2312.01319. The Erdős similarity conjecture, as asserted in the abstract:
-- an infinite set of real numbers cannot be affinely embedded into every
-- measurable set of positive Lebesgue measure.
theorem main :
    ∀ A : Set ℝ, A.Infinite →
      ∃ E : Set ℝ, MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
        ∀ c d : ℝ, d ≠ 0 → ¬ (fun x : ℝ => c + d * x) '' A ⊆ E := by
  sorry

end OMA.S_arxiv_2312_01319
