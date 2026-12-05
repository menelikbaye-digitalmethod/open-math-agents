import Mathlib

/-!
# A214305: Fermat pseudoprimes to base 2 with two prime factors

Source: https://oeis.org/A214305
Author of the entry and of the conjectures: Marius Coman, Jul 12 2012.

Conjectures (from the entry):
1. "Conjecture: For any biggest prime factor of a Poulet number p1 with two prime factors,
   there exists a series with infinitely many Poulet numbers p2 formed this way:
   p2 mod (p1 - d) = d, where d is the biggest prime factor of p1."
2. "Conjecture: Any Poulet number p2 divisible by d can be written as (p1 - d)*n + d, where
   n is a positive integer, if there exists a smaller Poulet number p1 with two prime
   factors divisible by d."
3. "Conjecture: For any biggest prime factor of a Poulet number p1 exists a series with
   infinitely many Poulet numbers p2 formed this way: p2 mod (p1 - d) = d, where d is the
   biggest prime factor of p1."

Formalization notes.
* A Poulet number (A001567) is a composite k with 2^(k-1) == 1 (mod k): here `IsPoulet k`
  says `1 < k`, `k` is not prime, and `2 ^ (k - 1) % k = 1`.
* "with two prime factors" is A214305 itself: the prime factors counted with multiplicity
  (the entry lists 1093^2), i.e. `(Nat.primeFactorsList k).length = 2`.
* `gpf k` is the biggest prime factor of `k` (the maximum of `Nat.primeFactors k`).
* In conjecture 2, d is the biggest prime factor of p1 (as in conjectures 1 and 3, and as in
  the entry's own discussion of it), p1 is smaller than p2, and n is a positive integer.
  Since d is a proper divisor of p1 here, the natural subtraction p1 - d does not truncate.
* The three conjectures of the entry are stated as one conjunction.
-/

namespace OMA.S_oeis_a214305

/-- Poulet number (A001567): composite k with 2^(k-1) == 1 (mod k). -/
def IsPoulet (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime ∧ 2 ^ (k - 1) % k = 1

/-- Number of prime factors counted with multiplicity. -/
def bigOmega (k : ℕ) : ℕ := (Nat.primeFactorsList k).length

/-- Biggest prime factor. -/
def gpf (k : ℕ) : ℕ := (Nat.primeFactors k).sup id

theorem main :
    (∀ p1 : ℕ, IsPoulet p1 → bigOmega p1 = 2 →
      Set.Infinite {p2 : ℕ | IsPoulet p2 ∧ p2 % (p1 - gpf p1) = gpf p1}) ∧
    (∀ p1 p2 : ℕ, IsPoulet p1 → bigOmega p1 = 2 → IsPoulet p2 → p1 < p2 → gpf p1 ∣ p2 →
      ∃ n : ℕ, 0 < n ∧ p2 = (p1 - gpf p1) * n + gpf p1) ∧
    (∀ p1 : ℕ, IsPoulet p1 →
      Set.Infinite {p2 : ℕ | IsPoulet p2 ∧ p2 % (p1 - gpf p1) = gpf p1}) := by
  sorry

end OMA.S_oeis_a214305
