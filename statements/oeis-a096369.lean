import Mathlib

/-!
# OEIS A096369: positivity conjecture

Source: https://oeis.org/A096369
Credit: @max-otc

T(n,k), for 1 ≤ n and 0 ≤ k < n, counts primes p with 2^(n-1) ≤ p < 2^n whose binary digit at position k (the coefficient of 2^k) is 1.
Conjecture: T(n,k) > 0 for all n > 1 and all 0 ≤ k < n.
Convention: offset n = 1, and bit k of p is (p / 2^k) % 2.
-/

namespace OMA.S_oeis_a096369

/-- T n k: the number of primes p with 2^(n-1) ≤ p < 2^n whose bit k equals 1. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter (fun p => p.Prime ∧ (p / 2 ^ k) % 2 = 1)).card

theorem main : ∀ n k : ℕ, 1 < n → k < n → 0 < T n k := by
  sorry

end OMA.S_oeis_a096369
