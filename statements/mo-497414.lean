import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Electric potential for configurations in the sphere — when is the critical point set a manifold?

Source: https://mathoverflow.net/questions/497414 (2025).
Credit: @yhay81

The question considers the electric potential `ρ(p) = ∑_{i<j} 1/|p_i - p_j|` on configurations
of `k` distinct points of the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`, and states among its examples: "When
`k = 3` the minimum consists of equilateral triangles on a great circle".

That claim about the minimum is stated here: for unit vectors `p₁, p₂, p₃ ∈ ℝⁿ⁺¹` (as
`EuclideanSpace ℝ (Fin (n + 1))`) that are pairwise distinct,
`1/|p₁ - p₂| + 1/|p₁ - p₃| + 1/|p₂ - p₃| ≥ √3`, with equality if and only if
`p₁ + p₂ + p₃ = 0`. Three unit vectors with sum `0` are exactly the vertices of an equilateral
triangle (side `√3`) inscribed in a great circle: their centroid is the centre of the sphere.

Not stated here: that there are no other critical points for `k = 3`, the other examples
(`k = 2`, `n = 1`, `(n, k) = (2, 4)`), and the question (for which `k` the critical point set
stops being a manifold).
-/

namespace OMA.S_mo_497414

/-- For three distinct points of the unit sphere the potential is at least `√3`, with equality
exactly for equilateral triangles on a great circle. -/
theorem main :
    ∀ (n : ℕ) (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin (n + 1))),
      ‖p₁‖ = 1 → ‖p₂‖ = 1 → ‖p₃‖ = 1 → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        Real.sqrt 3 ≤ 1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ ∧
        (1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖ = Real.sqrt 3 ↔ p₁ + p₂ + p₃ = 0) := by
  sorry

end OMA.S_mo_497414
