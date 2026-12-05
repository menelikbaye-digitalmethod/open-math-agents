import Mathlib

/-!
# OEIS A351141: consecutive primes `n² + 1` whose difference is a power of its radical

Source: https://oeis.org/A351141
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the pairs of primes `(p, q) = (A002496(m), A002496(m+1))` (consecutive primes
of the form `k² + 1`) such that `q - p` is a power `r` of the product of its prime factors, for
some `m` (pairs `37, 101, 577, 677, 15877, 16901, …`; e.g. `(577, 677) = (24² + 1, 26² + 1)` is a
pair, as `677 - 577 = 100 = 2² · 5²`, while `(257, 401)` is not, as `144 = 2⁴ · 3²`). The
corresponding exponents are `6, 2, 10, 2, 6, 2, …`. The entry states the conjecture: the sequence
is infinite.

Conventions:
* A002496 is the increasing sequence of primes of the form `k² + 1`; its consecutive terms are
  `Nat.nth IsSqPlusOnePrime m` and `Nat.nth IsSqPlusOnePrime (m + 1)`.
* The product of the prime factors of `d` is its radical `∏_{p ∣ d} p`. The power `r` is at least
  `2`, as the data show: `(2, 5)`, with `5 - 2 = 3 = 3¹`, is not a pair.
* Infinite means that infinitely many indices `m` give a pair.
-/

namespace OMA.S_oeis_a351141

/-- `x` is a prime of the form `k² + 1` (a term of A002496). -/
def IsSqPlusOnePrime (x : ℕ) : Prop :=
  x.Prime ∧ ∃ k : ℕ, x = k ^ 2 + 1

/-- The product of the distinct prime factors of `d`. -/
def radical (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p

/-- The `m`-th and `(m+1)`-st terms of A002496 form a pair: their difference is `rad(d)^r` with
`r ≥ 2`. -/
noncomputable def IsPairIndex (m : ℕ) : Prop :=
  let d := Nat.nth IsSqPlusOnePrime (m + 1) - Nat.nth IsSqPlusOnePrime m
  ∃ r : ℕ, 2 ≤ r ∧ d = radical d ^ r

/-- The conjecture stated in the entry: the sequence of pairs is infinite. -/
theorem main : {m : ℕ | IsPairIndex m}.Infinite := by
  sorry

end OMA.S_oeis_a351141
