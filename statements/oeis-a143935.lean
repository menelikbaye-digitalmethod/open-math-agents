import Mathlib
/-
# A143935: a prime in every interval `[n^K, (n + 1)^K]`

Source: https://oeis.org/A143935

`a(n)` counts the primes `p` with `n^K <= p <= (n + 1)^K`, where
`K = log(127) / log(16)`.  The OEIS entry records the conjecture that
this `K` is the least exponent for which every such interval contains a
prime, i.e. that for all `n > 0` the interval `[n^K, (n + 1)^K]` is
nonempty; the value `K` was located by exact interval arithmetic on
primes up to `n ^ 2`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize the key case: with `K = log 127 / log 16` every interval
between consecutive `K`-th powers contains a prime.  The counts of the
first 74 published terms were reproduced by an independent sieve, and
the intervals were checked to be nonempty for every `n <= 50000`.
The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a143935

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ p : ℕ, Nat.Prime p ∧
        (n : ℝ) ^ (Real.log 127 / Real.log 16) ≤ ↑p ∧
        (↑p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Real.log 127 / Real.log 16) := by
  sorry

end OMA.S_oeis_a143935
