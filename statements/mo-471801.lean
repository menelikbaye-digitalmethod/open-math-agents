import Mathlib

namespace OMA.S_mo_471801

def step (u : ℂ × ℂ) : ℂ × ℂ := (u.2, u.2^2 - u.1^2)

def excluded (u : ℂ × ℂ) : Prop :=
  u = (0, 0) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, 0)

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ u : ℂ × ℂ,
    (step^[k]) u = u ∧ ¬ excluded u ∧
    ∃ P : Polynomial ℤ, P ≠ 0 ∧
      ∀ n : ℕ, Polynomial.aeval ((step^[n]) u).1 P = 0 := by
  sorry

end OMA.S_mo_471801
