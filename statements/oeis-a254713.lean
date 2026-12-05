import Mathlib

/-!
# OEIS A254713: `k` such that the Goldbach partitions of `2k` have a prime number of distinct parts

Source: https://oeis.org/A254713
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists, in increasing order, all numbers `k` such that the number of distinct parts
of all Goldbach partitions of `2k` (writings `2k = p + q` with `p, q` prime) is prime:
`4, 5, 6, 7, 11, 13, 17, 19, 23, 29, 31, 53, …` (offset 1). Examples from the entry: the only
Goldbach partition of `8` is `3 + 5`, with the `2` distinct parts `3, 5`; the partitions of `10`
are `5 + 5` and `3 + 7`, with the `3` distinct parts `3, 5, 7`. The entry states the conjecture:
`a(k)` is prime for `k > 3` (tested for `k` up to `3·10^4`).

Conventions:
* A prime `p` is a part of some Goldbach partition of `2k` exactly when `p < 2k` and `2k - p` is
  prime, so the number of distinct parts is the number of such `p`.
* The sequence is increasing with `a(1) = 4`, `a(2) = 5`, `a(3) = 6`, so its terms of index
  `k > 3` are exactly its members greater than `6`; the conjecture says each of them is prime.
-/

namespace OMA.S_oeis_a254713

/-- The number of distinct parts of all Goldbach partitions of `2k`. -/
def goldbachParts (k : ℕ) : ℕ :=
  ((Finset.range (2 * k)).filter fun p => p.Prime ∧ (2 * k - p).Prime).card

/-- The conjecture stated in the entry: every member `k > 6` of A254713 (every term of index
greater than `3`) is prime. -/
theorem main : ∀ k : ℕ, (goldbachParts k).Prime → 6 < k → k.Prime := by
  sorry

end OMA.S_oeis_a254713
