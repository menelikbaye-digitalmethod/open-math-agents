import Mathlib

/-!
# When open balls have diameter strictly less than twice their radius

Source: https://mathoverflow.net/questions/475982

For a ball of positive radius, the condition is that its sufficiently
thin outer annulus has Gromov products uniformly bounded away from zero
at the center. The criterion is pointwise in the center and radius.
-/

namespace OMA.S_mo_475982

noncomputable def gromovProduct {X : Type*} [MetricSpace X] (x y z : X) : ℝ :=
  (dist x y + dist x z - dist y z) / 2

theorem main : ∀ (X : Type*) [MetricSpace X] (x : X) (r : ℝ), 0 < r →
    (Metric.diam (Metric.ball x r) < 2 * r ↔
      ∃ ε : ℝ, 0 < ε ∧
        ∀ y z, r - ε < dist x y → dist x y < r →
          r - ε < dist x z → dist x z < r →
          ε ≤ gromovProduct x y z) := by
  sorry

end OMA.S_mo_475982
