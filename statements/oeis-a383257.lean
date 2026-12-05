import Mathlib

/-!
# A383257: Let p = prime(n), then a(n) is the non-p-smooth part of (p-1)!+1.

Source: https://oeis.org/A383257
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A383257 (Mike Jones, Apr 29 2025), conjecture of Chai
Wah Wu: Conjecture: a(n) = k/p^2 if n = 3, 6, or 103 and a(n) = k/p otherwise.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 103, 329891, 2834329, 1230752346353, 336967037143579,
  48869596859895986087, 10513391193507374500051862069, 8556543864909388988268015483871,
  10053873697024357228864849950022572972973, ...).
* p = prime(n) (`pr n`); k = (p-1)! + 1. The p-smooth part of k is the product of the prime powers
  q^e exactly dividing k with q <= p (helper `smooth`, over `Nat.primeFactors k` with exponents
  `Nat.factorization k q`); the non-p-smooth part is k divided by it (an exact division).
* a(n) is the non-p-smooth part k / smooth p k; the claimed values k/p^2 and k/p are
  natural-number divisions (exact by Wilson's congruence in the second case and by the conjecture
  itself in the first). The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a383257

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The p-smooth part of k: the product of q^(v_q(k)) over the primes q <= p dividing k. -/
def smooth (p k : ℕ) : ℕ := ∏ q ∈ k.primeFactors.filter (· ≤ p), q ^ k.factorization q

/-- The conjecture recorded in A383257. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((pr n - 1).factorial + 1) / smooth (pr n) ((pr n - 1).factorial + 1) =
      if n = 3 ∨ n = 6 ∨ n = 103 then ((pr n - 1).factorial + 1) / pr n ^ 2
      else ((pr n - 1).factorial + 1) / pr n := by
  sorry

end OMA.S_oeis_a383257
