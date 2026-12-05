import Mathlib

/-! # Finding balls with big measure
Source: https://mathoverflow.net/questions/450952

A sufficient condition is a uniform measure expansion bound at arbitrarily
small scales. Any positive fraction below its reciprocal works.
-/
namespace OMA.S_mo_450952
open Set Metric MeasureTheory
open scoped ENNReal

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) (δ R : ℝ),
      μ univ ≠ 0 → 0 < δ → 0 < R →
      (∀ x : X, ∀ t : ℝ, 0 < t → t < R → μ (ball x t) < ENNReal.ofReal (δ * t ^ n)) →
      ∀ C : ℝ≥0∞, 1 ≤ C → C < ⊤ →
        (∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
          ∀ x : X, μ (ball x (3*s)) ≤ C * μ (ball x s)) →
        ∀ l : ℝ≥0∞, 0 < l → l < C⁻¹ → ∀ r : ℝ, 0 < r → r < R →
          ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ F : Finset X,
            (↑F : Set X).PairwiseDisjoint (fun x => ball x s) ∧
            l * μ univ < ∑ x ∈ F, μ (ball x s) := by sorry
end OMA.S_mo_450952
