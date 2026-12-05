import Mathlib

/-!
# A087594: Define dd(n) = the number formed by concatenating the absolute difference of successive digits. Sequence contains primes p such that dd(p)=q is a prime, dd(q) is also a prime = r and so on until a single-digit prime (2,3,5,7) arises. (Primes in which the number formed by successive digit differences are primes at every step until a single-digit prime is obtained.).

Source: https://oeis.org/A087594
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A087594 (Amarnath Murthy, Sep 18 2003): Conjecture:
Sequence is infinite.

Conventions:
* The sequence has offset 0 (data 13, 29, 31, 41, 47, 53, 61, 79, 83, 97, 103, 113, ...).
* dd(n) is computed on the little-endian digit list `Nat.digits 10 n`: the absolute differences |a
  - b| = max a b - min a b of adjacent digits, in the same positional order, are read as a decimal
  number by `Nat.ofDigits 10` (so leading zeros are dropped and dd of a one-digit number is 0).
* The condition says that there is k >= 1 such that p, dd(p), ..., dd^k(p) are all prime and
  dd^k(p) is a single-digit number (`dd^[j]` is the j-fold iterate); k >= 1 because the terms are
  primes to which dd is applied at least once (the data start at 13).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a087594

/-- dd(n): the number whose decimal digits are the absolute differences of successive decimal
digits of n (leading zeros dropped); 0 for one-digit n. -/
def dd (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.zipWith (fun a b : ℕ => max a b - min a b)
    (Nat.digits 10 n) (Nat.digits 10 n).tail)

/-- p is a term of A087594. -/
def T (p : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (∀ j : ℕ, j ≤ k → (dd^[j] p).Prime) ∧ dd^[k] p < 10

/-- The conjecture recorded in A087594. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a087594
