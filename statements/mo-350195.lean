import Mathlib

/-! # Hausdorff dimension between $(1,2)$
Source: https://mathoverflow.net/questions/350195

The property is admitting a countable cover by sets of finite c-dimensional
Hausdorff measure. The same threshold works in every metric space, equipped
with its Borel measurable structure.
-/
namespace OMA.S_mo_350195

open Set MeasureTheory

theorem main :
    ∃ c : NNReal, 1 < c ∧ c < 2 ∧
      ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (s : Set X),
        ((1 < dimH s ∧ dimH s < (c : ENNReal)) →
          ∃ t : ℕ → Set X,
            s ⊆ ⋃ n, t n ∧ ∀ n, Measure.hausdorffMeasure (c : ℝ) (t n) < ⊤) ∧
        (((c : ENNReal) < dimH s ∧ dimH s < 2) →
          ¬ ∃ t : ℕ → Set X,
            s ⊆ ⋃ n, t n ∧ ∀ n, Measure.hausdorffMeasure (c : ℝ) (t n) < ⊤) := by
  sorry

end OMA.S_mo_350195
