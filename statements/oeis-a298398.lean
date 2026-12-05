import Mathlib

/-!
# OEIS A298398: smallest odd `b` with all prime divisors of `(b^(2n) + 1)/2` congruent to `1 (mod 2n)`

Source: https://oeis.org/A298398
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest odd `b > 1` such that `(b^(2n) + 1)/2` has all prime divisors
`p ≡ 1 (mod 2n)` (offset 1: `3, 3, 5, 3, 9, 5, 15, 3, …`; e.g. `(9^10 + 1)/2 = 41 · 42521761`
with both factors `≡ 1 (mod 10)`, so `a(5) = 9`). The entry states the conjecture: `a(n)` exists
for every `n` (implied by Schinzel's hypothesis H).

Conventions:
* For odd `b`, `b^(2n) + 1` is even, so `(b^(2n) + 1)/2` is exact.
* The prime divisors of `m` are the primes `p ∣ m`; the indices are `n ≥ 1`.
-/

namespace OMA.S_oeis_a298398

/-- The conjecture stated in the entry: for every `n ≥ 1` there is an odd `b > 1` such that every
prime divisor `p` of `(b^(2n) + 1)/2` satisfies `p ≡ 1 (mod 2n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ b : ℕ, Odd b ∧ 1 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ (b ^ (2 * n) + 1) / 2 → p % (2 * n) = 1 := by
  sorry

end OMA.S_oeis_a298398
