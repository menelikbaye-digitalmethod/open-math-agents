import Mathlib

/-!
# Pushforwards in Wijsman topology

Source: https://mathoverflow.net/questions/504132
Credit: @marcusbuffett
-/

open Set Filter Metric
open scoped Topology ENNReal

namespace OMA.S_mo_504132

/-- Wijsman convergence is pointwise convergence of all distance evaluations.
Pushforward by taking the closure of the image preserves this convergence
when all inverse images of closed balls are compact. Continuous real maps
can fail to preserve it without the compactness condition. -/
theorem main :
    (∀ (X Y ι : Type*) [MetricSpace X] [MetricSpace Y] (l : Filter ι)
      (A : ι → Set X) (S : Set X) (f : X → Y),
      IsClosed S → Continuous f →
      (∀ (z : Y) (r : ℝ≥0∞), r ≠ ∞ → IsCompact (f ⁻¹' Metric.closedEBall z r)) →
      (∀ x : X, Tendsto (fun i => infEDist x (A i)) l (𝓝 (infEDist x S))) →
      ∀ y : Y, Tendsto (fun i => infEDist y (closure (f '' A i))) l
        (𝓝 (infEDist y (closure (f '' S))))) ∧
    (∃ (f : ℝ → ℝ) (A : ℕ → Set ℝ) (S : Set ℝ),
      Continuous f ∧ (∀ n, IsClosed (A n)) ∧ IsClosed S ∧
      (∀ x : ℝ, Tendsto (fun n => infEDist x (A n)) atTop (𝓝 (infEDist x S))) ∧
      ¬ ∀ y : ℝ, Tendsto (fun n => infEDist y (closure (f '' A n))) atTop
        (𝓝 (infEDist y (closure (f '' S))))) := by
  sorry

end OMA.S_mo_504132
