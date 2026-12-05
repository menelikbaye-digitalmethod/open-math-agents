import Mathlib

/-! Source: https://mathoverflow.net/questions/406409 -/

namespace OMA.S_mo_406409

open scoped BigOperators InnerProductSpace

/-- The two caps in directions v and -v are counted by the threshold
on the absolute projection. The Gram eigenvalue bounds their count
from both sides through the sum of squared projections. -/
theorem main :
    ∀ (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin 3))
      (v : EuclideanSpace ℝ (Fin 3)) (lam t : ℝ),
      (∀ i, ‖X i‖ = 1) → ‖v‖ = 1 → 0 ≤ t → t ≤ 1 →
      (∑ i, ⟪v, X i⟫_ℝ • X i) = lam • v →
      ∃ k : ℕ,
        k = Set.ncard {i : Fin n | t ≤ |⟪v, X i⟫_ℝ|} ∧
        t ^ 2 * (k : ℝ) ≤ lam ∧ lam ≤ (k : ℝ) + t ^ 2 * (n - (k : ℝ)) := by sorry

end OMA.S_mo_406409
