import Mathlib

/-!
# Approximation of general measures by finite measures

Source: https://mathoverflow.net/questions/378284
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_378284

def finiteApproximations {E : Type*} [MeasurableSpace E]
    (T : ℕ → Measure E → Measure E) : Prop :=
  (∀ n, Measurable (T n)) ∧
    (∀ n μ, T n μ univ ≤ n) ∧
    ∀ μ A, MeasurableSet A → μ A = ⨆ n, T n μ A

/-- Measurable approximation operators exist exactly when the measurable
atoms form a countable partition into measurable sets. Whenever they exist,
the operators can also fix every measure already below the mass bound. -/
theorem main :
    ∀ (E : Type) [MeasurableSpace E],
      let atomic := (∀ x : E, MeasurableSet (measurableAtom x)) ∧
        (range (measurableAtom : E → Set E)).Countable
      ((∃ T : ℕ → Measure E → Measure E, finiteApproximations T) ↔ atomic) ∧
        (atomic → ∃ T : ℕ → Measure E → Measure E, finiteApproximations T ∧
          ∀ (n : ℕ) (μ : Measure E), μ univ ≤ (n : ℝ≥0∞) → T n μ = μ) := by
  sorry

end OMA.S_mo_378284
