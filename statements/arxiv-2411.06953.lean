import Mathlib

namespace OMA.S_arxiv_2411_06953

/-- The power series with constant term 1 and subsequent coefficients
given by `a`, with the first nonconstant term indexed by zero. -/
private noncomputable def series (a : ℕ → ℤ) (x : ℝ) : ℝ :=
  1 + ∑' n : ℕ, (a n : ℝ) * x ^ (n + 1)

/-- The connectedness locus in the paper's parameter square, including
diagonal points according to the same common-root condition. -/
private def locus : Set (ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ |p.2| < 1 ∧
    ∃ a : ℕ → ℤ, (∀ n, -1 ≤ a n ∧ a n ≤ 1) ∧
      series a p.1 = 0 ∧ series a p.2 = 0}

/-- Rosler, arXiv:2411.06953, Conjecture 7.1
(https://arxiv.org/html/2411.06953).
Every point of the connectedness locus has distinct points of the
same locus in every neighborhood. -/
theorem main :
    ∀ p ∈ locus, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ q ∈ locus, q ≠ p ∧ dist q p < epsilon := by
  sorry

end OMA.S_arxiv_2411_06953
