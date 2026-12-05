import Mathlib

/-!
# A217620: Primes of the form 2*n^2 + 82*n + 39

Source: https://oeis.org/A217620
Credit: @trnorga

The entry lists the primes among the values of the quadratic `q n = 2*n^2 + 82*n + 39`
for `n = 0, 1, 2, ...`; its program is `Select[Table[2 n^2 + 82 n + 39, {n, 600}], PrimeQ]`,
i.e. the prime values of `q` are exactly the terms. `q 0 = 39` and `q 1 = 123` are composite,
so the data begins `211, 499, 823, 1579, 2011, ...`, matching `q 2 = 211`. Since `q` is strictly
increasing on `ℕ`, distinct `n` give distinct values, so the terms of the sequence are exactly the
numbers `q n` at which `q n` is prime, and the conjecture of the entry

  Conjecture: 2^a(n)-1 is not prime; in other words, these primes are included in A054723.

is stated below in the equivalent form: no prime value of `q` is an exponent of a Mersenne prime.
(A054723 is the sequence of prime exponents `p` for which `2^p - 1` is composite.)

The statement is a transcription of the labelled conjecture; it is not claimed to be proved here.
-/

namespace OMA.S_oeis_a217620

/-- The quadratic `2*n^2 + 82*n + 39` whose prime values are the terms of A217620. -/
def q (n : ℕ) : ℕ := 2 * n ^ 2 + 82 * n + 39

/--
Conjecture (OEIS A217620): for every prime `p` of the form `2*n^2 + 82*n + 39` the number
`2^p - 1` is not prime, i.e. every term of this sequence belongs to A054723.
-/
theorem main : ∀ n : ℕ, (q n).Prime → ¬ (2 ^ q n - 1).Prime := by
  sorry

end OMA.S_oeis_a217620
