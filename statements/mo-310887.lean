import Mathlib

namespace OMA.S_mo_310887

/-- For a strongly convex smooth function, compare two radial segments
between the same pair of level sets. The relative gaps, measured from
the outer radius, differ by at most the smoothness to convexity ratio.
Coordinates are translated so the minimizer is the origin. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (p : E → E →L[ℝ] ℝ) (α β : ℝ),
      0 < α → α ≤ β → (∀ x, f 0 ≤ f x) → (∀ x, HasFDerivAt f (p x) x) →
      (∀ x y,
        f x + p x (y - x) + α / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
        f y ≤ f x + p x (y - x) + β / 2 * ‖y - x‖ ^ 2) →
      ∀ (y₁ y₂ : E) (r₁ r₂ : ℝ),
        y₁ ≠ 0 → y₂ ≠ 0 → r₁ ∈ Set.Icc 0 1 → r₂ ∈ Set.Icc 0 1 →
        f (r₁ • y₁) = f (r₂ • y₂) → f y₁ = f y₂ →
        let g₁ := ‖y₁ - r₁ • y₁‖ / ‖y₁‖
        let g₂ := ‖y₂ - r₂ • y₂‖ / ‖y₂‖
        g₁ ≤ (β / α) * g₂ ∧ g₂ ≤ (β / α) * g₁ := by
  sorry

end OMA.S_mo_310887
