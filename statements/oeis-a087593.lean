import Mathlib

/-!
# A087593: Define dd(n) = the number formed by concatenating the absolute difference of successive digits. Sequence contains primes p such that dd(p) is also prime. (Primes in which the number formed by successive digit difference is also a prime.).

Source: https://oeis.org/A087593
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A087593 (Amarnath Murthy, Sep 18 2003): Conjecture:
Sequence is infinite.

Conventions:
* The sequence has offset 0 (data 13, 29, 31, 41, 47, 53, 61, 79, 83, 97, 101, 103, ...).
* dd(n) is computed on the little-endian digit list `Nat.digits 10 n`: the absolute differences |a
  - b| = max a b - min a b of adjacent digits, in the same positional order, are read as a decimal
  number by `Nat.ofDigits 10` (so leading zeros are dropped and dd of a one-digit number is 0).
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a087593

/-- dd(n): the number whose decimal digits are the absolute differences of successive decimal
digits of n (leading zeros dropped); 0 for one-digit n. -/
def dd (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.zipWith (fun a b : ℕ => max a b - min a b)
    (Nat.digits 10 n) (Nat.digits 10 n).tail)

/-- p is a term of A087593. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ (dd p).Prime

/-- The conjecture recorded in A087593. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a087593
