import Mathlib

/-!
# A401236: Primorial-base exponentials of primes after primorials plus one

Source: https://oeis.org/A401236
Credit: @harryxo

The entry states that every term of A401236 belongs to A373846. A373846
consists of positive integers whose primorial-base logarithm is prime.

Formalization notes

* `primeAt i` indexes the primes starting with 2 at index zero.
  `primeWeight i` is the product of the first i primes, with empty product 1.
* The i-th mixed-radix digit of m is m divided by that weight, reduced
  modulo the i-th radix. The radix and the prime base of the associated
  power are both `primeAt i`. The first m positions suffice because
  each radix is at least two, so the weight at position m exceeds m.
* The logarithm sums the weights of the prime factors with multiplicity.
  A prime p has index equal to the number of primes strictly below p.
* At every index n, including zero, `primeAfterPrimorial n` is the least
  prime at least two above the product of the first n primes. This models
  A035345, and `a` applies the primorial-base exponential to its term.

`main` says that the logarithm of every term is prime. A disproof would
exhibit an index whose term fails the primality condition for A373846.
-/

namespace OMA.S_oeis_a401236

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def primeWeight (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, primeAt j

noncomputable def primeDigit (m i : ℕ) : ℕ := m / primeWeight i % primeAt i

noncomputable def primorialExp (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, primeAt i ^ primeDigit m i

noncomputable def primorialLog (m : ℕ) : ℕ :=
  (m.primeFactorsList.map (fun p => primeWeight (Nat.count Nat.Prime p))).sum

noncomputable def primeAfterPrimorial (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (primeWeight n + 2))

noncomputable def a (n : ℕ) : ℕ := primorialExp (primeAfterPrimorial n)

theorem main : ∀ n : ℕ, Nat.Prime (primorialLog (a n)) := by
  sorry

end OMA.S_oeis_a401236
