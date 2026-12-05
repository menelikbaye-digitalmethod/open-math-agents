import Mathlib

/-!
# A389860: totient equations with exactly 1, 2 or 3 solutions and integer mean

Source: https://oeis.org/A389860
Credit: @faddat

OEIS name: a(n) is the least number k such that the equation phi(x) = k has exactly n
solutions and the arithmetic mean of these solutions is an integer, or -1 if no such
number exists.

OEIS comment: It is conjectured that a(n) = -1 for n = 1, 2, and 3. (a(1) = -1 is
equivalent to Carmichael's totient function conjecture.)

So the conjecture says: for n = 1, 2, 3 there is no k such that phi(x) = k has exactly
n solutions x whose arithmetic mean is an integer, that is, whose sum is divisible by n.
Solutions are positive integers x (Lean's `Nat.totient 0 = 0` is excluded explicitly).
The solution set of phi(x) = k is always finite, so it is described by a finite set.
-/

namespace OMA.S_oeis_a389860

/-- Conjecture: if `n ∈ {1, 2, 3}` and `s` is the set of all positive solutions of
`φ(x) = k`, with exactly `n` elements, then the mean of `s` is not an integer. -/
theorem main : ∀ n k : ℕ, (n = 1 ∨ n = 2 ∨ n = 3) →
    ∀ s : Finset ℕ, (∀ x : ℕ, x ∈ s ↔ 0 < x ∧ Nat.totient x = k) → s.card = n →
      ¬ n ∣ ∑ x ∈ s, x := by
  sorry

end OMA.S_oeis_a389860
