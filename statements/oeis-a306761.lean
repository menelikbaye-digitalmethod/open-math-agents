import Mathlib

/-!
# A306761: Let digsum(k) = A007953(k) denote the digital sum of k. The sequence lists the smallest integer k such that digsum(k) = digsum (k/d(1)) = digsum (k/d(2)) = ... = digsum (k/d(n)) where d(i) are the n distinct prime factors of k.

Source: https://oeis.org/A306761
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A306761 (Michel Lagneau, Mar 08 2019), Conjecture 1:
Conjecture 1: a(n) == 0 (mod 54) for n > 1.

Conventions:
* The sequence has offset 1 (data 27, 54, 270, 4158, 20790, 270270, 36506106, 464053590,
  18621166410, ...).
* digsum(k) is `(Nat.digits 10 k).sum`; the n distinct prime factors of k are the elements of
  `Nat.primeFactors k` (exactly n of them). a(n) is the least k with exactly n distinct prime
  factors such that digsum(k/p) = digsum(k) for each prime factor p (the divisions are exact); the
  conjecture is stated for every least such k (`IsLeast`).
-/

namespace OMA.S_oeis_a306761

/-- The set whose least element is a(n). -/
def S (n : ℕ) : Set ℕ :=
  {k : ℕ | k.primeFactors.card = n ∧ ∀ p ∈ k.primeFactors, (Nat.digits 10 (k / p)).sum =
      (Nat.digits 10 k).sum}

/-- The conjecture recorded in A306761. -/
theorem main : ∀ n k : ℕ, 1 < n → IsLeast (S n) k → 54 ∣ k := by
  sorry

end OMA.S_oeis_a306761
