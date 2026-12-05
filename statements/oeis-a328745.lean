import Mathlib

/-!
# OEIS A328745: Dirichlet g.f. Product_{p prime} 1 / (1 - p^(-s))^p

Source: https://oeis.org/A328745
Credit: @max-otc

Claim: Sum_{k=1..n} a(k) ~ c * n^2, where c = 0.40373...
Conventions: offset 1, a(n) = Product over p^k exactly dividing n of binomial(p + k - 1, k).
The decimal 0.40373... is read as a constant c with 0.40373 ≤ c < 0.40374.
The asymptotic is stated as: the partial sum divided by n^2 tends to c.
-/

namespace OMA.S_oeis_a328745

/-- `a n = ∏_{p^k ∥ n} choose (p + k - 1) k`, for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, Nat.choose (p + n.factorization p - 1) (n.factorization p)

theorem main : ∃ c : ℝ, (0.40373 : ℝ) ≤ c ∧ c < 0.40374 ∧
    Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a k : ℝ)) / (n : ℝ) ^ 2)
      Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a328745
