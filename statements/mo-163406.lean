import Mathlib

open MeasureTheory
open scoped Pointwise

namespace OMA.S_mo_163406

/-- MathOverflow 163406. Is there an uncountable set of reals whose sum
with any closed Lebesgue-null set is a proper subset of the real line? -/
theorem main :
    ∃ A : Set ℝ, ¬ A.Countable ∧
      ∀ B : Set ℝ, IsClosed B → volume B = 0 → A + B ≠ Set.univ := by
  sorry

end OMA.S_mo_163406
