import Mathlib

/-! # How to optimally choose points for multivariable Hermite interpolation?
Source: https://mathoverflow.net/questions/254572

Negative minimax answer without quantitative regularity assumptions. Fix any finite
query set and any proposed interpolant H for the all-zero Hermite data (we allow even
non-polynomial H). At every unsampled point its worst-case error is unbounded, even
restricting the possible inputs to smooth functions. Thus no node selection yields a
finite data-only error guarantee. -/
namespace OMA.S_mo_254572

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n m : ℕ) (S : Finset (Space n)) (z : Space n), z ∉ S →
    ∀ (H : Space n → ℝ) (B : ℝ), ∃ f : Space n → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ x ∈ S, f x = 0 ∧ ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0) ∧
      B < |f z - H z| := by sorry

end OMA.S_mo_254572
