import Mathlib

/-!
# A177900: smallest `k` with (sum of the proper divisors of `k`) = the `n`-th prime.

Source: https://oeis.org/A177900
Credit: @trnorga

OEIS definition: `a(n)` is the smallest positive integer `k` such that the sum of the
proper divisors of `k` equals the `n`-th prime, or `0` if the `n`-th prime belongs to
A005114 (the untouchable numbers, i.e. no such `k` exists).

Conjecture (from the entry, T. D. Noe's comment on A037020): assuming the Goldbach
conjecture one shows that all primes except `2` and `5` are the sum of the proper
divisors of some number. Equivalently, the only primes that are untouchable
(A005114) are `2` and `5`; said of the sequence, `a(n) = 0` exactly for `n = 0` and
`n = 2`, i.e. exactly for the primes `2` and `5`.

Formalization notes:
* `Nat.nth Nat.Prime n` is the `n`-th prime in zero-based indexing, so index `0` is
  the prime `2`, matching the OEIS offset `1` read off by one.
* `a n` is `sInf` of the set of suitable `k`, which is `0` when that set is empty;
  this is exactly the OEIS convention that `a n = 0` when no such `k` exists.
* Control (computed): the first terms are 0, 4, 0, 8, 21, 27, 39, 65, 57, 115, 32, 155,
  as in the entry, and among the primes below 3000 only 2 and 5 fail to occur as the
  sum of the proper divisors of some k < 300000.
-/

namespace OMA.S_oeis_a177900

/-- Sum of the proper divisors of `k` (i.e. `sigma k - k`), which is `0` for `k = 0`. -/
def properDivSum (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.erase k, d

/-- `a n` is the smallest positive `k` whose proper divisors sum to the `n`-th prime
(`0` if there is none). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ properDivSum k = Nat.nth Nat.Prime n}

/-- The only primes that are not the sum of the proper divisors of any positive
integer are `2` and `5`: that is, `a n = 0` exactly for `n = 0` and `n = 2`. -/
theorem main : ∀ n : ℕ, a n = 0 ↔ n = 0 ∨ n = 2 := by
  sorry

end OMA.S_oeis_a177900
