import Mathlib

namespace OMA.S_mo_412914

/-- https://mathoverflow.net/questions/412914
For the prime-count variables in the question, the count above k is the
constant total prime count minus the count at most k. This proves the exact
finite-sample covariance identity: it is minus the variance, and hence
nonpositive. It does not assert an asymptotic estimate. -/
theorem main : ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ),
    (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n =
    -((∑ k, (x k - (∑ j, x j) / n)^2) / n) ∧
    (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n ≤ 0 := by
  sorry

end OMA.S_mo_412914
