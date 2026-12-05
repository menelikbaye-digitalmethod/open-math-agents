import Mathlib

/-!
# OEIS A182938: a(n) = Product binomial(p_j, e_j) over n = Product p_j^e_j

Source: https://oeis.org/A182938
Credit: @max-otc

Claim: the partial sums satisfy Sum_{k=1..n} a(k) ~ c * n^2 with c = 0.33754...
Conventions: offset 1, a(1) = 1 (empty product), sums over k from 1 to N.
The constant is stated as an existing limit c with |c - 0.33754| < 1e-5, which covers both truncation and rounding of 0.33754...
-/

namespace OMA.S_oeis_a182938

/-- A182938: product over the prime factors p of n of choose p (exponent of p in n). -/
def a (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, Nat.choose p (n.factorization p)

theorem main : ∃ c : ℝ, |c - 0.33754| < 1e-5 ∧
    Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2)
      Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a182938
