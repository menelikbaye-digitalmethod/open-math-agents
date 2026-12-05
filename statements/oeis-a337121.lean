import Mathlib

/-!
# OEIS A337121: representations of prime(n) as p1 + p2 - MaxOddPrimeFactor(p1 - p2)

Source: https://oeis.org/A337121
Credit: @max-otc

a(n) counts pairs of odd primes p1 > p2 with p1 < prime(n), p1 > p2 - M(p1 - p2)
and prime(n) = p1 + p2 - M(p1 - p2). Here M(m) is the largest odd prime factor of m, or 1 if none.
Conventions: offset 4, prime(n) is the n-th prime (1-indexed), computed by a bounded search
for the next prime (Bertrand's postulate guarantees it is found).
I read p1 > p2 because the sequence requires p1 - p2 to be a positive integer.
The condition p1 > p2 - M is written as p2 < p1 + M, which is equivalent in ℕ.
The equation is written as p1 + p2 = prime(n) + M to avoid truncated subtraction.
The conjecture is that a(n) > 0 for all n ≥ 4.
-/

namespace OMA.S_oeis_a337121

/-- Largest odd prime factor of m, or 1 if there is none. -/
def M (m : ℕ) : ℕ := max 1 ((m.primeFactors.filter (fun p => p ≠ 2)).sup id)

/-- The smallest prime greater than p (bounded search, found by Bertrand's postulate). -/
def nextPrime (p : ℕ) : ℕ :=
  ((List.range (2 * p + 2)).find? (fun q => decide (p < q ∧ Nat.Prime q))).getD 0

/-- The primes, 0-indexed: 2, 3, 5, ... -/
def prime0 : ℕ → ℕ
  | 0 => 2
  | k + 1 => nextPrime (prime0 k)

/-- The n-th prime (1-indexed). -/
def pr (n : ℕ) : ℕ := prime0 (n - 1)

/-- Number of pairs (p1, p2) of odd primes with p2 < p1 < prime(n), p2 < p1 + M(p1 - p2),
and p1 + p2 = prime(n) + M(p1 - p2). -/
def a (n : ℕ) : ℕ :=
  (((Finset.range (pr n)) ×ˢ (Finset.range (pr n))).filter (fun x : ℕ × ℕ =>
    Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1 ≠ 2 ∧ x.2 ≠ 2 ∧ x.2 < x.1 ∧
    x.2 < x.1 + M (x.1 - x.2) ∧
    x.1 + x.2 = pr n + M (x.1 - x.2))).card

theorem main : ∀ n : ℕ, 4 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a337121
