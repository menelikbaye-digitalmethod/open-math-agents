import Mathlib

/-!
# Existence of a probability measure with "confined" zero measure sets

Source: https://mathoverflow.net/questions/110972
Credit: @marcusbuffett
-/

namespace OMA.S_mo_110972

open scoped BigOperators

open MeasureTheory Set

/-- Every positive measurable set can be divided into two positive measurable sets. -/
def Atomless {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ E : Set X, MeasurableSet E → μ E ≠ 0 →
    ∃ F ⊆ E, MeasurableSet F ∧ μ F ≠ 0 ∧ μ (E \ F) ≠ 0

/-- It suffices to have countably many measurable test sets, one contained in
each measurable set outside the prescribed family. Each test set may have its
own atomless probability measure witnessing positivity. -/
theorem main : ∀ {X : Type*} [MeasurableSpace X] (N : Set (Set X)) (A : ℕ → Set X),
    (∀ i, MeasurableSet (A i)) →
    (∀ E : Set X, MeasurableSet E → E ∉ N → ∃ i, A i ⊆ E) →
    (∀ i, ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Atomless μ ∧ μ (A i) ≠ 0) →
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Atomless μ ∧
      ∀ E : Set X, MeasurableSet E → μ E = 0 → E ∈ N := by
  sorry

end OMA.S_mo_110972
