import Mathlib

/-!
# A303603: maximum distance between primes in Goldbach partitions of `2n`

Source: https://oeis.org/A303603
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the maximum distance between primes in
Goldbach partitions of `2n`, or `2n` if there are no Goldbach
partitions of `2n` (a Goldbach partition of `2n` is a pair of primes
`p, q` with `p + q = 2n`); `a(n) = 0` iff the only Goldbach partition
of `2n` is `n + n`. Example: `a(8) = 10` since `16 = 5+11 = 3+13` and
`max_diff = 13 - 3 = 10`.

Conjecture (verbatim in the comments of A303603): only the first terms
are `0` and all further terms are bigger than `0` — the data has
`a(1) = a(2) = a(3) = 0`, so the conjecture is `a(n) > 0` for
`n ≥ 4`, i.e. every `2n ≥ 8` admits a Goldbach partition `p + q` with
`p < q` (a non-symmetric one).

## Encoding

* `main` states the conjecture directly: for every `n ≥ 4` there exist
  primes `p < q` with `p + q = 2n`.
-/

namespace OMA.S_oeis_a303603

/-- The conjecture of A303603: every `n ≥ 4` has `a(n) > 0` — `2n`
admits a non-symmetric Goldbach partition `p + q` with `p < q` both
prime. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n → ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a303603
