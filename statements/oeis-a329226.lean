import Mathlib

/-!
# OEIS A329226: numbers `m` that divide `6^(m+1) + 1`

Source: https://oeis.org/A329226
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `m` that divide `6^(m+1) + 1` (offset 1:
`1, 37, 16987849, 2416266949, …`). The entry states the general conjecture: for `k > 1`,
`k^(m+1) ≡ -1 (mod m)` has an infinite number of positive solutions.

Conventions:
* The sequence is the case `k = 6`. For natural numbers, `k^(m+1) ≡ -1 (mod m)` means
  `m ∣ k^(m+1) + 1`.
* Positive solutions are the `m ≥ 1`; infinitely many means the set of solutions is infinite.
-/

namespace OMA.S_oeis_a329226

/-- The conjecture stated in the entry: for every `k > 1`, `k^(m+1) ≡ -1 (mod m)` has
infinitely many positive solutions `m`. -/
theorem main : ∀ k : ℕ, 1 < k → {m : ℕ | 0 < m ∧ m ∣ k ^ (m + 1) + 1}.Infinite := by
  sorry

end OMA.S_oeis_a329226
