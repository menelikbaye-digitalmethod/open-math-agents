import Mathlib

/-! Source: https://mathoverflow.net/questions/482338 -/

namespace OMA.S_mo_482338

/-- The positive-index series is unchanged by adding its zero-index term. -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) ^ 3 * Real.sin (n * Real.pi * x))

/-- The inverted Fourier series converges absolutely at badly approximable numbers and diverges at every Liouville number. -/
theorem main : ∀ x : ℝ,
    ((∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ a : ℤ,
        c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) →
      Summable (fun n => |term x n|)) ∧
    (Liouville x → ¬ Summable (term x)) := by sorry

end OMA.S_mo_482338
