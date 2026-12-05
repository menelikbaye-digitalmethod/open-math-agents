import Mathlib

namespace OMA.S_mo_270412

noncomputable def sinc : ℂ → ℂ := dslope Complex.sin 0

noncomputable def F (z : ℂ) : ℂ :=
  ∏' k : ℕ, sinc (((1 / 2 : ℝ) ^ k : ℝ) * z)

theorem main : F 0 = 1 ∧ Differentiable ℂ F ∧
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖F z‖ ≤ C * Real.exp (B * |z.im|) / (1 + |z.re| ^ n) := by
  sorry

end OMA.S_mo_270412
