import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_311480

def Covers (P : Finset ℂ) (M : Set ℂ) (ε : ℝ) : Prop :=
  ∀ x ∈ M, ∃ p ∈ P, dist x p ≤ ε

/- Even finite disjoint unions of smooth circles can have fixed positive length
and arbitrarily large covering number at any prescribed positive radius. -/
theorem main : ∃ v : ℝ≥0∞, 0 < v ∧ v < ⊤ ∧
    ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ,
    ∃ (r : ℝ) (c : Fin (N + 1) → ℂ),
      0 < r ∧
      (∀ i j, i ≠ j → 2 * r < dist (c i) (c j)) ∧
      let M := ⋃ i, Metric.sphere (c i) r
      IsCompact M ∧ Measure.hausdorffMeasure 1 M = v ∧
      ∀ P : Finset ℂ, Covers P M ε → N + 1 ≤ P.card := by
  sorry

end OMA.S_mo_311480
