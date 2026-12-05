import Mathlib

/-!
# OEIS A368640: a(n) is never -1

Source: https://oeis.org/A368640
Credit: @max-otc

Claim: for every n > 0 there is a prime p whose gap to the next prime is exactly 2n, such that the gap before p (from the previous prime) and the gap after the next prime are both different from 2n. This says a(n) is never -1 for n > 0.
Conventions: primes are indexed from 0 via Nat.nth Nat.Prime (so 2 is index 0). The prime p = nth k has no previous prime when k = 0, which is handled explicitly. The case n = 0 (a(0) = 2) is not part of the claim.
-/

namespace OMA.S_oeis_a368640

/-- The gap between the k-th prime (0-indexed) and the next prime. -/
noncomputable def gap (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

/-- For every n > 0 there is a prime (index k) starting a gap of size 2n, not preceded
by a gap of size 2n and not followed by a gap of size 2n. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ,
    gap k = 2 * n ∧ (k = 0 ∨ gap (k - 1) ≠ 2 * n) ∧ gap (k + 1) ≠ 2 * n := by
  sorry

end OMA.S_oeis_a368640
