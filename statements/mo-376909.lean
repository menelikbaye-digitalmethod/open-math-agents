import Mathlib

/-! Source: https://mathoverflow.net/questions/376909 -/

namespace OMA.S_mo_376909

/-- Is there a discrete law with full support on the nonnegative integers
and finite variance strictly below its mean? -/
theorem main : ∃ (p : ℕ → ℝ) (μ m₂ : ℝ),
    (∀ n, 0 < p n) ∧ HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) μ ∧
    HasSum (fun n : ℕ => (n : ℝ)^2 * p n) m₂ ∧ m₂ - μ^2 < μ := by sorry

end OMA.S_mo_376909
