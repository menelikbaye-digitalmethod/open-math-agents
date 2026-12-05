import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_273700

def feasibleProfit (M : Set (ℝ × ℝ)) (ε : ℝ) : Set ℝ :=
  {v | ∃ z ∈ M, z.1 ≤ ε ∧ z.2 = v}

def dualUpper (M : Set (ℝ × ℝ)) (ε : ℝ) : Set ℝ :=
  {d | ∃ multiplier : ℝ, 0 ≤ multiplier ∧ ∀ z ∈ M, z.2 + multiplier * (ε - z.1) ≤ d}

noncomputable def meanMoment {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (f : ι → X → ℝ) (μ : ι → Measure X) : ℝ :=
  (∑ i, ∫ x, f i x ∂μ i) / Fintype.card ι

def momentRegion {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (cost : ι → X → ℝ) (profit : X → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ μ : ι → Measure X, (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i, Integrable (cost i) (μ i)) ∧ (∀ i, Integrable profit (μ i)) ∧
    z = (meanMoment cost μ, meanMoment (fun _ => profit) μ)}

theorem main :
    (∀ (M : Set (ℝ × ℝ)) (ε : ℝ), Convex ℝ M →
      (∃ z ∈ M, z.1 < ε) → (∃ a b : ℝ, 0 ≤ b ∧ ∀ z ∈ M, z.2 ≤ a + b * z.1) →
      ∃ V : ℝ, IsLUB (feasibleProfit M ε) V ∧ IsLeast (dualUpper M ε) V) ∧
    (∀ (ι X : Type*) [Fintype ι] [Nonempty ι] [MeasurableSpace X] [MeasurableSingletonClass X]
      (cost : ι → X → ℝ) (profit : X → ℝ) (center : ι → X) (ε : ℝ) (a : ι → ℝ) (b : ℝ),
      0 < ε → (∀ i, cost i (center i) = 0) → 0 ≤ b →
      (∀ i x, profit x ≤ a i + b * cost i x) →
      ∃ V : ℝ, IsLUB (feasibleProfit (momentRegion cost profit) ε) V ∧
        IsLeast (dualUpper (momentRegion cost profit) ε) V) := by
  sorry

end OMA.S_mo_273700
