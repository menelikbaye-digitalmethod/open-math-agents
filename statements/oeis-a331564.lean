import Mathlib

/-!
# OEIS A331564: products of a twin-prime average with a smaller twin prime

Source: https://oeis.org/A331564 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of twin primes p < A014574(n), such that p*A014574(n) is in
A014574, where A014574 lists the averages of twin prime pairs (4, 6, 12, 18,
30, ...).

Conjecture (in the entry): a(n) > 0 for all n, except n = 10 where
A014574(n) = 108.

Formalization notes:
* m is in A014574 iff m - 1 and m + 1 are both prime (the average of the twin
  pair (m-1, m+1)); quantifying over such m ≠ 108 is quantifying over n ≠ 10.
* Twin primes (A001097) are the primes p with p - 2 or p + 2 prime, as the
  entry's examples show (for m = 6 it counts p = 3 and p = 5).
-/

namespace OMA.S_oeis_a331564

/-- p is a twin prime (A001097): p is prime and p - 2 or p + 2 is prime. -/
def IsTwinPrime (p : ℕ) : Prop := p.Prime ∧ ((p - 2).Prime ∨ (p + 2).Prime)

/-- m is the average of a twin prime pair (A014574). -/
def IsTwinAverage (m : ℕ) : Prop := (m - 1).Prime ∧ (m + 1).Prime

/-- Every twin-prime average m ≠ 108 has a twin prime p < m with p*m again a
twin-prime average. -/
theorem main :
    ∀ m : ℕ, IsTwinAverage m → m ≠ 108 →
      ∃ p : ℕ, IsTwinPrime p ∧ p < m ∧ IsTwinAverage (p * m) := by
  sorry

end OMA.S_oeis_a331564
