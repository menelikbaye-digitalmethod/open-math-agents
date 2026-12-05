import Mathlib

/-! Source: https://mathoverflow.net/questions/326294 -/

namespace OMA.S_mo_326294

open MeasureTheory Filter
open scoped ENNReal Topology

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- L-infinity on the closed ball, with its restricted Lebesgue measure. -/
noncomputable abbrev BallLp (d : ℕ) (R : ℝ) :=
  Lp ℝ ∞ (volume.comap
    (Subtype.val : Metric.closedBall (0 : Euclidean d) R → Euclidean d))

/-- Every Bochner Lp function with values in L-infinity on the closed ball is a limit in the mixed norm of compactly supported smooth functions with bounded derivatives through order two. The L-infinity norm uses the essential supremum on the ball. -/
theorem main : ∀ (d : ℕ) (R : ℝ) (p : ℝ≥0∞) (f : Euclidean d → BallLp d R),
  1 < p → p < ∞ → MemLp f p volume →
    ∃ g : ℕ → Euclidean d → BallLp d R,
      (∀ n, HasCompactSupport (g n) ∧ ContDiff ℝ 2 (g n) ∧
        ∀ k ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ C) ∧
      Tendsto (fun n => eLpNorm (g n - f) p volume) atTop (𝓝 0) := by sorry

end OMA.S_mo_326294
