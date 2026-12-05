import Mathlib

/-!
# A108315: Composite numbers n such that a^v + b^v + c^v + ... is prime, where abc... is the prime
factorization of n and v is the number of primes dividing n (counted with repetition).

Source: https://oeis.org/A108315
Credit: @trnorga

The entry's comment (Jason Earls) records one conjecture:

  Conjecture: there are infinitely many consecutive values.

that is, infinitely many `n` such that `n` and `n + 1` both belong to the sequence. The source
names the consecutive pairs (74, 75), (152, 153), (325, 326) among the first few.

Reading of the source:
* `n = a * b * c * ...` is the prime factorization of `n` with the primes repeated as often as they
  occur, so `v` is the number of prime factors of `n` counted with multiplicity: 12 = 2 * 2 * 3
  gives v = 3 and 2^3 + 2^3 + 3^3 = 43.
* `a^v + b^v + c^v + ...` therefore adds `p ^ v` once for each occurrence of the prime `p`, i.e. it
  is the sum over `p` of `e_p * p ^ v`, where `e_p` is the exponent of `p` in `n`. The entry's own
  example confirms this reading: 26 = 2 * 13, v = 2, and 2^2 + 13^2 = 173 is prime.
* The sequence lists the composite `n` whose sum is prime; its offset is 1, which the infinitude
  claim below does not depend on.
-/

namespace OMA.S_oeis_a108315

/-- `v` of A108315: the number of prime factors of `n`, counted with multiplicity (0 for n = 0
and n = 1). -/
def omega (n : ℕ) : ℕ := ∑ p ∈ n.factorization.support, n.factorization p

/-- `a^v + b^v + c^v + ...` of A108315, where `n = a * b * c * ...` lists the prime factors of `n`
with repetition and `v = omega n` is their number: the prime `p` occurs `e_p` times, so it
contributes `e_p * p ^ v` to the sum. -/
def factorPowerSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support, n.factorization p * p ^ omega n

/-- Membership in A108315: `n` is composite and `factorPowerSum n` is prime. -/
def IsTerm (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ (factorPowerSum n).Prime

/-- A108315, Jason Earls' conjecture: there are infinitely many consecutive values, i.e. infinitely
many `n` such that both `n` and `n + 1` are terms of the sequence. -/
theorem main : Set.Infinite {n : ℕ | IsTerm n ∧ IsTerm (n + 1)} := by
  sorry

end OMA.S_oeis_a108315
