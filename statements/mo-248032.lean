import Mathlib

namespace OMA.S_mo_248032

theorem main : ∀ (M : ℕ) (x : Fin M → ℝ) (L A : ℝ), 0 < L →
    (∀ t : ℝ, L < t → t < L ^ A →
      ∑ i, Real.cos (x i * t^2) / Real.exp ((x i * t)^2) ≤ -(1/2 : ℝ)) →
    (L ^ A)^2 ≤ (2 * (M : ℝ) + 1) * L^2 := by sorry

end OMA.S_mo_248032
