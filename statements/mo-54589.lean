import Mathlib

/-! Source: https://mathoverflow.net/questions/54589 -/

namespace OMA.S_mo_54589

/-- Quadratic on the range of coordinates attained on the sphere. -/
def quadraticOnUnit (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, f t = a * t^2 + b * t + c

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (u : Fin n → Fin k → ℝ) (f : Fin n → ℝ → ℝ) (g : Fin k → ℝ → ℝ),
    LinearIndependent ℝ u →
    (∀ i, ∑ j, (u i j)^2 = 1) →
    (∀ i, ∃ j l, j ≠ l ∧ u i j ≠ 0 ∧ u i l ≠ 0) →
    (∀ x : Fin k → ℝ, (∑ j, (x j)^2) = 1 →
      (∑ i, f i (∑ j, u i j * x j)) = ∑ j, g j (x j)) →
    (∀ i, quadraticOnUnit (f i)) ∧ (∀ j, quadraticOnUnit (g j)) := by sorry

end OMA.S_mo_54589
