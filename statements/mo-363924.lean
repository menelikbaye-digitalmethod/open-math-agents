import Mathlib

namespace OMA.S_mo_363924

noncomputable def F (M p _x : ℝ) : ℝ := M - Real.sqrt (abs p)

noncomputable def u (ε C x : ℝ) : ℝ := ε + (max 0 (x + C)) ^ 3 / 12

def UniformlyElliptic (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
    ∀ (M p x N : ℝ), 0 ≤ N →
      lam * N ≤ F (M + N) p x - F M p x ∧
      F (M + N) p x - F M p x ≤ Lam * N

theorem main :
    UniformlyElliptic F ∧
    ∀ K : ℝ, 0 < K → ∃ ε : ℝ, 0 < ε ∧
      ContDiff ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) (u ε (1 / 4)) ∧
      (∀ x : ℝ, |x| < 1 → 0 < u ε (1 / 4) x) ∧
      (∀ x : ℝ, F (deriv (deriv (u ε (1 / 4))) x) (deriv (u ε (1 / 4)) x) x = 0) ∧
      K < u ε (1 / 4) (1 / 2) / u ε (1 / 4) (-1 / 2) := by
  sorry

end OMA.S_mo_363924
