import Mathlib

/-!
# Shifted Hadamard product for a holomorphic power series

Source: https://mathoverflow.net/questions/148548
Credit: @marcusbuffett
-/

namespace OMA.S_mo_148548

open scoped NNReal ENNReal

/-- The coefficient of order k comes from the first series at k and
the conjugated series at k-d, with the prescribed scalar normalization. -/
noncomputable def lagged (d : ℕ) (scale : ℝ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  if d < k then (scale : ℂ)^d * a k * star (a (k - d)) else 0

theorem main : ∀ (d : ℕ) (scale : ℝ) (a : ℕ → ℂ),
    1 ≤ d → 0 < scale → a 0 = 0 → 1 ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius →
    (1 ≤ (FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)).radius) ∧
    AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) (lagged d scale a))
      (Metric.eball 0 1) := by
  sorry

end OMA.S_mo_148548
