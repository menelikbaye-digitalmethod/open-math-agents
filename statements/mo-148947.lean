import Mathlib

/-! Source: https://mathoverflow.net/questions/148947 -/

namespace OMA.S_mo_148947

/-- Bounded dependence on the weight through g and uniform quadratic growth
at the attained minima suffice for continuity of the minimizer of w * g + h. -/
theorem main :
    ∀ (m : ℕ) (g h : EuclideanSpace ℝ (Fin m) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin m)) (B c : ℝ),
      0 ≤ B → 0 < c → (∀ y, |g y| ≤ B) →
      (∀ w y, w * g (x w) + h (x w) + c * dist (x w) y ^ 2 ≤ w * g y + h y) →
      Continuous x := by sorry

end OMA.S_mo_148947
