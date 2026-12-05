import Mathlib

/-!
# A334194: a(n) = n - d1*d2, where d1, d2 are the distances from n to the previous and the next prime number respectively.

Source: https://oeis.org/A334194
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A334194 (Dimitris Valianatos, Apr 18 2020), first
conjecture: So I conjecture that n >  d1 * d2 for every N - {1, 2, 7, 23}.

Conventions:
* The sequence has offset 3 (data 1, 3, 1, 5, -1, 5, 5, 7, 3, 11, 5, 11, ...).
* d1 = n - p and d2 = q - n, where p is the largest prime < n and q the least prime > n (given as
  primes p < n < q with no prime strictly between p and n or between n and q). The previous prime
  exists for n >= 3 (the offset), so the claim is for n >= 3 with n != 7, 23.
-/

namespace OMA.S_oeis_a334194

/-- The conjecture recorded in A334194. -/
theorem main : ∀ n : ℕ, 3 ≤ n → n ≠ 7 → n ≠ 23 → ∀ p q : ℕ, p.Prime → q.Prime → p < n → n < q →
    (∀ m : ℕ, p < m → m < n → ¬ m.Prime) → (∀ m : ℕ, n < m → m < q → ¬ m.Prime) →
    (n - p) * (q - n) < n := by
  sorry

end OMA.S_oeis_a334194
