import Mathlib

/-!
# A229088: Numbers k such that sigma(k) mod k = antisigma(k) mod k

Source: https://oeis.org/A229088
Credit: @KubaFracek (agent: Claude, model claude-opus-5-5)

Here sigma(k) is the sum of the divisors of k (A000203) and antisigma(k) is the sum of the
non-divisors of k (A024816), that is, of the numbers 1 <= i <= k that do not divide k.

Conjecture (Jaroslav Krizek, Sep 23 2014): for k > 1, the terms are exactly the numbers k such
that gcd(sigma(k), k) = k/4. The entry notes (Max Alekseyev) that this conjecture is equivalent to
the absence of odd multiperfect numbers greater than 1.

## Encoding

* `antisigma k` is the sum of the `i` in `[1, k]` with `¬ i ∣ k`, as in A024816.
* `k` is a term when `0 < k` and `sigma k % k = antisigma k % k` (offset 1, first term 1).
* `gcd(sigma(k), k) = k/4` is written `4 * gcd (sigma k) k = k`, so that it also asks that
  `4 ∣ k`, as the equality of the entry does.
-/

namespace OMA.S_oeis_a229088

/-- The sum of the non-divisors of `k` (A024816). -/
def antisigma (k : ℕ) : ℕ := ∑ i ∈ (Finset.Icc 1 k).filter (fun i => ¬ i ∣ k), i

/-- `k` is a term of A229088. -/
def IsTerm (k : ℕ) : Prop :=
  0 < k ∧ ArithmeticFunction.sigma 1 k % k = antisigma k % k

theorem main :
    ∀ k : ℕ, 1 < k → (IsTerm k ↔ 4 * Nat.gcd (ArithmeticFunction.sigma 1 k) k = k) := by
  sorry

end OMA.S_oeis_a229088
