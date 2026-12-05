import Mathlib

/-!
# OEIS A328033: numbers `m` that divide `7^m + 6`

Source: https://oeis.org/A328033
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `m` that divide `7^m + 6` (offset 1: `1, 13, 793, 1943, 150341, …`). The entry
states the general conjecture: for `k > 1`, `k^m ≡ 1 - k (mod m)` has an infinite number of
positive solutions.

Conventions:
* The sequence is the case `k = 7` (`7^m ≡ 1 - 7 (mod m)` means `m ∣ 7^m + 6`).
  The conjecture quantifies over every `k > 1`; for `k ≥ 2`, `k^m ≡ 1 - k (mod m)` means
  `m ∣ k^m + k - 1` (all quantities natural numbers, `k - 1 ≥ 1`).
* Positive solutions are the `m ≥ 1`; infinitely many means the set of solutions is infinite.
-/

namespace OMA.S_oeis_a328033

/-- The conjecture stated in the entry: for every `k > 1`, `k^m ≡ 1 - k (mod m)` has infinitely
many positive solutions `m`. -/
theorem main : ∀ k : ℕ, 1 < k → {m : ℕ | 0 < m ∧ m ∣ k ^ m + (k - 1)}.Infinite := by
  sorry

end OMA.S_oeis_a328033
