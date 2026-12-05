import Mathlib

/-!
# Is it true that p-integrable function can be written as a convolution of an integrable function and p-integrable function?

Source: https://mathoverflow.net/questions/474653
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_474653

open MeasureTheory
open scoped Convolution ENNReal

theorem main :
    ∀ (n : ℕ) (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp f p volume →
        ∃ g h : EuclideanSpace ℝ (Fin n) → ℝ,
          MemLp g 1 volume ∧ MemLp h p volume ∧
            f =ᵐ[volume]
              MeasureTheory.convolution g h (ContinuousLinearMap.mul ℝ ℝ) volume := by
  sorry

end OMA.S_mo_474653

