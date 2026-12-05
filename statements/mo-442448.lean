import Mathlib

/-!
# A closed-graph correspondence on probability measures

Source: Julian, https://mathoverflow.net/questions/442448
Credit: @ihor-sokoliuk
-/

namespace OMA.S_mo_442448

open MeasureTheory

/-- On a nondegenerate closed real interval, can every probability measure be assigned
a nonempty set that misses part of its support, with the assignment having closed graph?
The topology on probability measures is the topology of weak convergence. -/
theorem main : ∀ a b : ℝ, a < b →
    let I := ↥(Set.Icc a b)
    ∃ φ : ProbabilityMeasure I → Set I,
      (∀ μ, (φ μ).Nonempty ∧ ¬ (μ : Measure I).support ⊆ φ μ) ∧
      IsClosed {z : ProbabilityMeasure I × I | z.2 ∈ φ z.1} := by
  sorry

end OMA.S_mo_442448
