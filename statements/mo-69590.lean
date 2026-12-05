import Mathlib

/-!
# A standard Borel probability with an atom

Source: https://mathoverflow.net/questions/69590
Credit: @marcusbuffett
-/

namespace OMA.S_mo_69590

open MeasureTheory

/-- Even a measurable map realizing the proposed transport need not exist.
An absolutely continuous measure on the interval cannot be the source
of the inverse of a measure isomorphism from this atomic space. -/
theorem main :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ¬ ∃ (f : ℝ → Set.Icc (0 : ℝ) 1) (ν : Measure (Set.Icc (0 : ℝ) 1)),
        AEMeasurable f μ ∧ ν ≪ (volume : Measure ℝ).comap Subtype.val ∧ μ.map f = ν := by
  sorry

end OMA.S_mo_69590
