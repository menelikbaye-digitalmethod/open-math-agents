import Mathlib

namespace OMA.S_mo_444926

/-- Source: https://mathoverflow.net/questions/444926
The arithmetic behind a rectangular-domain construction: if the ratio of
squared side lengths is irrational, two eigenvalue expressions
m² + alpha n² can coincide only when the natural index pairs coincide.
This does not formalize the rectangle's eigenfunctions or completeness. -/
theorem main : ∀ (alpha : ℝ) (ha : Irrational alpha) (m n p q : ℕ) (h : (m : ℝ)^2 + alpha * (n : ℝ)^2 = (p : ℝ)^2 + alpha * (q : ℝ)^2), m = p ∧ n = q := by
  sorry

end OMA.S_mo_444926
