import Mathlib

/-!
# A292876: irregular table of the `k` with `A039654 k = prime n`

Source: https://oeis.org/A292876
Credit: @trnorga

A039653 is the map `x |-> sigma x - 1` (with `a(0) = 0`), and `A039654 n` is the prime reached by
iterating `A039653` starting at `n`, or `-1` if no prime is ever reached. The n-th row of this
table lists every `k` with `A039654 k = prime n`.

The conjecture recorded in the entry is, verbatim:

  `A039653(x) >= x with equality iff x is prime, and all orbits of A039653 are conjectured to end
  in such a fixed point prime p = A039654(k) for any k in this orbit.`

A039654 phrases the same claim as `it appears nearly certain that a prime is always reached for
n > 1`, and its comment notes the dichotomy used in `step` below: `sigma n > n` for `n > 1`, and
`sigma n = n + 1` only for prime `n`, so an orbit either reaches a prime (and stays there forever,
because `sigma p = p + 1` for prime `p` fixes `p`) or grows without bound. The conjecture is that
the second alternative never happens.

A039654 has offset 2, and the orbit of `1` is `1 -> 0 -> 0`, the only degenerate orbit; hence the
claim is stated for `2 <= n`, exactly the range in which the entry's own iteration and program are
defined. Reaching a prime and reaching a fixed point of `step` coincide from the first step on,
because `step p = p` for prime `p` and `step n > n` for composite `n > 1`.

The table itself is finite only under this conjecture (each row is a subset of `[2, p]`), and the
entry's further remarks, e.g. that the flattened table is a permutation of the integers greater
than 1, are consequences of the orbit claim rather than separate statements.
-/

namespace OMA.S_oeis_a292876

/-- A039653: one less than the sum of the divisors of `n` (so `0` at `0` and at `1`). -/
def step (n : ℕ) : ℕ := (Nat.divisors n).sum id - 1

/-- The orbit of every `n >= 2` under `A039653` reaches a prime, a fixed point of `A039653`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, Nat.Prime ((step^[k]) n) := by
  sorry

end OMA.S_oeis_a292876
