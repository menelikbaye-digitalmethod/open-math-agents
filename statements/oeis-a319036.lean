import Mathlib

/-!
# OEIS A319036: consecutive triangular numbers with exactly `2n` divisors

Source: https://oeis.org/A319036
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest triangular number `T(k)` such that both it and its successor `T(k+1)`
have exactly `2n` divisors, or `0` if no such pair of consecutive triangular numbers exists
(offset 1: `0, 6, 153, 66, 0, 3916, 0, 1770, …`; e.g. `T(3) = 6` and `T(4) = 10` both have
`4` divisors, so `a(2) = 6`). The entry states the conjecture: the only primes `p` for which
`a(p) > 0` are `2` and `3`.

Conventions:
* `T(k) = k (k + 1) / 2` (exact, `k (k + 1)` being even), and the number of divisors is
  `(Nat.divisors m).card`. `T(0) = 0` has no divisors in Mathlib, so `k = 0` never contributes.
* `a(p) > 0` means that some pair of consecutive triangular numbers both have exactly `2p`
  divisors.
-/

namespace OMA.S_oeis_a319036

/-- The `k`-th triangular number. -/
def T (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- The conjecture stated in the entry: if `p` is prime and `T(k)`, `T(k+1)` both have exactly
`2p` divisors for some `k`, then `p = 2` or `p = 3`. -/
theorem main : ∀ p : ℕ, p.Prime →
    (∃ k : ℕ, (T k).divisors.card = 2 * p ∧ (T (k + 1)).divisors.card = 2 * p) →
      p = 2 ∨ p = 3 := by
  sorry

end OMA.S_oeis_a319036
