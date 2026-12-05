import Mathlib

/-!
# OEIS A196934: primes as centres of prime progressions `p - 6k, p, p + 6k`

Source: https://oeis.org/A196934
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the first occurrence of `n` in A078498 (offset 1: `5, 8, 18, 14, 25, 38, 43, …`).
The entry states the conjecture: any prime number `p` greater than `11` can be the center term
of an arithmetic progression prime chain `p - 6k, p, p + 6k`, with `k > 0`.

Conventions:
* A prime chain means that all three terms are primes; `p - 6k` is natural-number subtraction,
  but a prime `p - 6k` is automatically positive, so no truncation can occur in a witness.
-/

namespace OMA.S_oeis_a196934

/-- The conjecture stated in the entry: every prime `p > 11` is the middle term of a prime
progression `p - 6k, p, p + 6k` with `k > 0`. -/
theorem main : ∀ p : ℕ, p.Prime → 11 < p →
    ∃ k : ℕ, 0 < k ∧ (p - 6 * k).Prime ∧ (p + 6 * k).Prime := by
  sorry

end OMA.S_oeis_a196934
