import Mathlib

/-!
# A372524: smallest composite k sharing exactly n distinct primes with sopfr(k)

Source: https://oeis.org/A372524
Credit: @max-otc

Conjecture (Daniel Suteu): omega(a(n)) = n+1 for all n >= 2, where omega is A001221.
Conventions: offset 0; a(n) is the least composite k (k > 1, not prime) such that the number of
primes dividing both k and sopfr(k) is exactly n. sopfr(k) is the sum of the prime factors of k
counted with multiplicity. a is defined with sInf (value 0 if no such k exists, which would make the claim false).
-/

namespace OMA.S_oeis_a372524

/-- sopfr k: sum of the primes dividing k, with repetition. -/
def sopfr (k : ℕ) : ℕ := k.primeFactorsList.sum

/-- Number of distinct primes shared by k and sopfr k. -/
def shared (k : ℕ) : ℕ := (k.primeFactors ∩ (sopfr k).primeFactors).card

/-- The sequence A372524: smallest composite k with exactly n shared distinct primes. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ shared k = n}

theorem main : ∀ n : ℕ, 2 ≤ n → (a n).primeFactors.card = n + 1 := by
  sorry

end OMA.S_oeis_a372524
