import Mathlib

namespace OMA.S_mo_376078

/-- The unnormalized tail estimate and scale distortion alone permit collapse.
Using the normalized tail estimates and comparable normalizing maps gives
the asserted two-sided Hölder bound in the scale range of the question. -/
theorem main :
    (∀ η ε : ℝ, 0 < η → η < 1 → 0 < ε → ε < 1 →
      ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E),
      0 < η → η ≤ 1 / 4 → η ≤ ε / 8 → 0 < ε → ε ≤ 1 →
      0 < d → d ≤ 1 / 2 → η ^ (2 * α + 2) < d → d ≤ η ^ (2 * α) →
      (∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖) →
      (∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖) →
      (∀ w, ‖T w‖ ≤ 2 * ‖U w‖) →
      |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α) →
      ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α) →
      ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α) →
      (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε)) := by
  sorry

end OMA.S_mo_376078
