import Mathlib

/-!
# OEIS A328138 conjecture: k^n ≡ 1 - k (mod n) has infinitely many solutions

Source: https://oeis.org/A328138
Credit: @max-otc

Conjecture: for every n > 1, the congruence k^n ≡ 1 - k (mod n) has infinitely many positive integer solutions k.
Conventions: k ranges over positive naturals; the congruence is taken in ℤ, so 1 - k is not truncated.
Not stated here: the claim that a(n) > 15n for large n, and the claim that no term is a multiple of 2, 3, 5, 7 or 13.
-/

namespace OMA.S_oeis_a328138

/-- The main conjecture: for all n > 1 there are infinitely many positive k with k^n ≡ 1 - k (mod n). -/
theorem main : ∀ n : ℕ, 1 < n →
    Set.Infinite {k : ℕ | 0 < k ∧ ((k : ℤ) ^ n ≡ 1 - (k : ℤ) [ZMOD (n : ℤ)])} := by
  sorry

end OMA.S_oeis_a328138
