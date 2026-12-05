import Mathlib

/-!
# OEIS A298299: smallest `b` with all prime divisors of `b^(2n) + 1` congruent to `1 (mod 2n)`

Source: https://oeis.org/A298299
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest `b > 0` such that `b^(2n) + 1` has all prime divisors `p ≡ 1 (mod 2n)`
(offset 1: `2, 2, 6, 2, 10, 6, 14, 2, …`; e.g. `10^10 + 1 = 101 · 3541 · 27961` with all prime
factors `≡ 1 (mod 10)`, so `a(5) = 10`). The entry states the conjecture: `a(n)` exists for every
`n` (implied by Schinzel's hypothesis H).

Conventions:
* The prime divisors of `m` are the primes `p ∣ m`; the indices are `n ≥ 1`.
* `a(n)` exists when some `b > 0` has the property.
-/

namespace OMA.S_oeis_a298299

/-- The conjecture stated in the entry: for every `n ≥ 1` there is `b > 0` such that every prime
divisor `p` of `b^(2n) + 1` satisfies `p ≡ 1 (mod 2n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ b : ℕ, 0 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ b ^ (2 * n) + 1 → p % (2 * n) = 1 := by
  sorry

end OMA.S_oeis_a298299
