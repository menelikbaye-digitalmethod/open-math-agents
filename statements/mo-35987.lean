import Mathlib

/-! # Multivariate Bisection
Source: https://mathoverflow.net/questions/35987

Finite-evaluation obstruction to a guaranteed bisection. Even with the full
boundary trace and any finite grid of extra evaluations (including the center),
the same data are consistent with a unique root in either of two diagonally
opposite open quarters. Thus neither coordinate bisection has a guaranteed
choice of half based on these data.
-/
namespace OMA.S_mo_35987

theorem main : ∀ S : Finset (ℝ × ℝ),
  ∀ lo hi : ℝ, -1 ≤ lo → lo < hi → hi ≤ 1 →
  ∃ (F : ℝ × ℝ → ℝ × ℝ) (t : ℝ), Continuous F ∧ lo < t ∧ t < hi ∧
    (∀ p, p ∈ S ∨ p.1 = -1 ∨ p.1 = 1 ∨ p.2 = -1 ∨ p.2 = 1 →
      F p = (1, p.1 - p.2)) ∧
    (∀ p, F p = (0, 0) ↔ p = (t, t)) := by sorry

end OMA.S_mo_35987
