import Mathlib

/-!
# A251360 conjecture: concatenating prime factors with or without multiplicity

Source: https://oeis.org/A251360

Credit: @max-otc

Conjecture (Chai Wah Wu): the numbers k with k = A037276(pi(k)) (concatenation of the prime factors of pi(k) with multiplicity, in increasing order) are exactly the numbers k with k = A084317(pi(k)) (concatenation of the distinct prime factors, in increasing order).
Conventions: k ranges over k ≥ 1. The concatenation of an empty list is 0.
-/

namespace OMA.S_oeis_a251360

/-- Decimal concatenation of a list of natural numbers, left to right. -/
def catList (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- A037276-style: concatenation of prime factors with multiplicity, increasing. -/
def withMult (n : ℕ) : ℕ := catList n.primeFactorsList

/-- A084317-style: concatenation of distinct prime factors, increasing. -/
def distinctCat (n : ℕ) : ℕ := catList (n.primeFactors.sort (· ≤ ·))

theorem main : ∀ k : ℕ, 1 ≤ k →
    (k = withMult (Nat.primeCounting k) ↔ k = distinctCat (Nat.primeCounting k)) := by
  sorry

end OMA.S_oeis_a251360
