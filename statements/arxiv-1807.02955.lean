import Mathlib

/-!
# The irrationality measure of pi is 2

Source: https://arxiv.org/abs/1807.02955
(The irrationality measure of pi as seen through the eyes of cos(n))
Credit: @faddat

The abstract shows that if limsup |cos n|^(n^2) is not 1 then the irrationality measure
of pi is exactly 2, and gives numerical evidence to support the conjecture that
mu(pi) = 2.

The irrationality measure mu(x) of a real number x is the supremum of the real numbers
mu for which the inequality 0 < |x - p/q| < 1/q^mu has infinitely many solutions in
integers p and q with q > 0.

For pi this set of exponents is bounded above (pi is known not to be a Liouville
number), so the real supremum below is the usual irrationality measure. If the set were
unbounded, Lean's `sSup` would return 0 and the statement would be false, as it should
be for an infinite irrationality measure.
-/

namespace OMA.S_arxiv_1807_02955

/-- The exponents `μ` such that `0 < |x - p / q| < 1 / q ^ μ` has infinitely many
solutions in integers `p` and positive integers `q`. -/
def exponents (x : ℝ) : Set ℝ :=
  {μ : ℝ | {pq : ℤ × ℕ | 0 < pq.2 ∧ 0 < |x - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ μ}.Infinite}

/-- The irrationality measure of `x`. -/
noncomputable def irrationalityMeasure (x : ℝ) : ℝ := sSup (exponents x)

/-- Conjecture: the irrationality measure of `π` is `2`. -/
theorem main : irrationalityMeasure Real.pi = 2 := by
  sorry

end OMA.S_arxiv_1807_02955
