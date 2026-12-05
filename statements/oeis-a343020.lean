import Mathlib

/-!
# OEIS A343020: smallest prime `p` with `τ(p+1) = 2^n`

Source: https://oeis.org/A343020
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest prime `p` such that `τ(p+1) = 2^n`, where `τ` is the number of divisors
(offset 1: `2, 5, 23, 167, 839, 7559, …`). The entry states the conjecture: `a(n)` is also the
smallest number `m` such that `τ(m+1) = τ(m)^n`.

Conventions:
* `τ(m)` is `(Nat.divisors m).card`; numbers are positive integers `m ≥ 1`, `n ≥ 1`.
* The conjecture: whenever `p` is the least prime with `τ(p+1) = 2^n`, it is also the least
  `m ≥ 1` with `τ(m+1) = τ(m)^n` (for a prime `m`, `τ(m)^n = 2^n`).
-/

namespace OMA.S_oeis_a343020

/-- The number of divisors. -/
def tau (m : ℕ) : ℕ :=
  m.divisors.card

/-- The conjecture stated in the entry: for `n ≥ 1`, the least prime `p` with `τ(p+1) = 2^n` is
the least `m ≥ 1` with `τ(m+1) = τ(m)^n`. -/
theorem main : ∀ n p : ℕ, 1 ≤ n → IsLeast {q : ℕ | q.Prime ∧ tau (q + 1) = 2 ^ n} p →
    IsLeast {m : ℕ | 1 ≤ m ∧ tau (m + 1) = tau m ^ n} p := by
  sorry

end OMA.S_oeis_a343020
