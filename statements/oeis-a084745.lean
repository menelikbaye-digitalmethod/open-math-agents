import Mathlib

/-!
# A084745: Smallest prime of the form n^k - k, or 0 if no such prime exists.

Source: https://oeis.org/A084745
Credit: @Cameron-Lyons

The comments of A084745 carry one conjecture:

*a(11) > 379749833583227. Conjecture: No entry is zero.*

An entry a(n) is zero exactly when no number of the form n^k - k is prime, so the conjecture is that
for every n in the range of the sequence (offset 2, so n ≥ 2) some n^k - k is prime, with k a
positive integer (A084746 lists the k; e.g. a(7) = 47 = 7^2 - 2). Natural-number subtraction is
harmless here: if n^k ≤ k the truncated difference is 0, which is not prime, so only genuine
values n^k - k > 0 can witness the statement.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a084745

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k - k).Prime := by
  sorry

end OMA.S_oeis_a084745
