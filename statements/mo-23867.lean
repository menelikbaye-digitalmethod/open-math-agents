import Mathlib

namespace OMA.S_mo_23867

/-- https://mathoverflow.net/questions/23867
If every prime divisor of N is at least k, the number ω(N) of distinct
prime divisors obeys k^ω(N) ≤ N. In particular, k>1 yields the logarithmic
bound ω(N) ≤ log N / log k; choosing k comparable to log N gives the
rough-number bound. The displayed inequality is the exact finite form. -/
theorem main : ∀ (N k : ℕ) (hN : 0 < N) (hk : ∀ p ∈ N.primeFactors, k ≤ p),
    k ^ N.primeFactors.card ≤ N := by
  sorry

end OMA.S_mo_23867
