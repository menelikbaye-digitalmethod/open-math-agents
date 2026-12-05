import Mathlib

/-!
# A129515: Central binomial coefficients with repeated prime factors.

Source: https://oeis.org/A129515
Name: numbers `m` such that `binomial(2*m, m)` has the same prime
factors as `binomial(2*k, k)` for some `k > m`.

Conjecture (P. Erdős, R. L. Graham, I. Z. Russa and E. G. Straus):
there are infinitely many such `m`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The set of prime factors is represented as a `Finset`.  The
definition was simulated independently (via Kummer's criterion) and
reproduces exactly the 44 terms of the b-file not exceeding 6000;
for every listed term the witness is `k = m + 1`.  The body stays
`sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a129515

/-- `primeFactors n` is the set of primes dividing `n`. -/
def primeFactors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)

/-- `samePrimeFactors m k` says that the central binomial coefficients
`binomial(2*m, m)` and `binomial(2*k, k)` have the same prime factors. -/
def samePrimeFactors (m k : ℕ) : Prop :=
  primeFactors (Nat.choose (2 * m) m) = primeFactors (Nat.choose (2 * k) k)

/-- `isTerm m` says that some later central binomial coefficient has
exactly the same prime factors as `binomial(2*m, m)`. -/
def isTerm (m : ℕ) : Prop := ∃ k, m < k ∧ samePrimeFactors m k

/-- Conjecture: there are infinitely many such `m`. -/
theorem main : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ isTerm m := by
  sorry

end OMA.S_oeis_a129515
