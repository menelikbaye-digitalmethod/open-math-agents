import Mathlib

/-!
# A094960: k such that the derivative of the k-th Bernoulli polynomial has integer coefficients

Source: https://oeis.org/A094960
Credit: @jarrettbranch

A094960 lists the positive integers `k` such that the derivative of the `k`-th Bernoulli polynomial
`B(k,x)` contains only integer coefficients: `1, 2, 4, 6, 10, 12, 28, 30, 36, 60`. The entry
records (Max Alekseyev): *If for a prime p >= 3, k ends with base-p digits a,b with a+b >= p, then
... k is not in this sequence ... Conjecture: for every integer k > 78, there exists a prime p >= 3
such that the sum of last two base-p digits of k is at least p. This conjecture would imply that
this sequence is finite and 60 is the last term.*

Conventions:
* The last two base-`p` digits of `k` are `k % p` (units) and `(k / p) % p` (the `p`'s digit). A
  missing digit (when `k < p`) is `0`, which is what `(k / p) % p` gives.
* `main` is the conjecture itself, not its consequence about A094960.
-/

namespace OMA.S_oeis_a094960

/-- Alekseyev's conjecture (OEIS A094960): every `k > 78` has a prime `p ≥ 3` for which the sum of
the last two base-`p` digits of `k` is at least `p`. -/
theorem main : ∀ k : ℕ, 78 < k → ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ≤ k % p + (k / p) % p := by
  sorry

end OMA.S_oeis_a094960
