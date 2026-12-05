import Mathlib

/-!
# A383578: Let p = prime(n), then a(n) is the p-smooth part of (p-1)! + 1.

Source: https://oeis.org/A383578
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A383578 (Mike Jones, Apr 30 2025), conjecture of Chai
Wah Wu: Conjecture: a(n) = p^2 if n = 3, 6 or 103 and a(n) = p otherwise.

Conventions:
* The sequence has offset 1 (data 2, 3, 25, 7, 11, 169, 17, 19, 23, 29, 31, 37, ...).
* p = prime(n) (`pr n`); k = (p-1)! + 1. The p-smooth part of k is the product of the prime powers
  q^e exactly dividing k with q <= p (helper `smooth`, over `Nat.primeFactors k` with exponents
  `Nat.factorization k q`); the non-p-smooth part is k divided by it (an exact division).
* The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a383578

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The p-smooth part of k: the product of q^(v_q(k)) over the primes q <= p dividing k. -/
def smooth (p k : ℕ) : ℕ := ∏ q ∈ k.primeFactors.filter (· ≤ p), q ^ k.factorization q

/-- The conjecture recorded in A383578. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    smooth (pr n) ((pr n - 1).factorial + 1) =
      if n = 3 ∨ n = 6 ∨ n = 103 then pr n ^ 2 else pr n := by
  sorry

end OMA.S_oeis_a383578
