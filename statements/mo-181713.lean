import Mathlib

namespace OMA.S_mo_181713

theorem main :
    ∀ (g : ℕ → ℕ) (α : ∀ n : ℕ, Fin (g n) → ℂ)
      (hg : ∃ C : ℕ, ∀ n : ℕ, g n ≤ C)
      (hα : ∀ n : ℕ, 2 ≤ n → ∀ i : Fin (g n), ‖α n i‖ ≤ Real.sqrt (n : ℝ))
      {s : ℂ},
      (3 : ℝ) / 2 < s.re →
      Summable (fun n : ℕ =>
        if 2 ≤ n then ∑ i : Fin (g n), ‖α n i * Complex.cpow (n : ℂ) (-s)‖ else 0) ∧
      Multipliable (fun n : ℕ =>
        if 2 ≤ n then ∏ i : Fin (g n), (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ else 1) := by
  sorry

end OMA.S_mo_181713
