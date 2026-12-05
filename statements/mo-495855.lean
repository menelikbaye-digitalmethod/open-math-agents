import Mathlib

/-! Source: https://mathoverflow.net/questions/495855 -/

namespace OMA.S_mo_495855

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Solves {n : ℕ} (F : V n → V n) (x₀ : V n) (x : ℝ → V n) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t)) t

/-- A bound on the transverse derivative ensures invariance of the zero
set for a global solution. A nonzero initial transverse derivative
precludes a solution which stays in the zero set. -/
theorem main : ∀ (n : ℕ) (F : V n → V n) (G : V n → ℝ) (x₀ : V n),
    Differentiable ℝ G → G x₀ = 0 →
    ((∃ x, Solves F x₀ x) →
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ p, ‖fderiv ℝ G p (F p)‖ ≤ C * ‖G p‖) →
      ∃ x, Solves F x₀ x ∧ ∀ t, G (x t) = 0) ∧
    (fderiv ℝ G x₀ (F x₀) ≠ 0 →
      ¬ ∃ x, Solves F x₀ x ∧ ∀ t, G (x t) = 0) := by sorry

end OMA.S_mo_495855
