import Mathlib

/-!
# A084743: Smallest prime of the form n^k + k, or 0 if no such prime exists.

Source: https://oeis.org/A084743
Credit: @Cameron-Lyons

The comments of A084743 carry one conjecture:

*a(5) > 5^18 +18 = 3814697265643. Conjecture: No entry is zero.*

An entry a(n) is zero exactly when no number of the form n^k + k is prime, so the conjecture is that
for every n in the range of the sequence (offset 1, so n ≥ 1) some n^k + k is prime. The exponents
k are positive integers (A093324 lists them; k = 0 would give 1, which is not prime anyway).

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a084743

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k + k).Prime := by
  sorry

end OMA.S_oeis_a084743
