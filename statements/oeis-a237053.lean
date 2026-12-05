import Mathlib

/-!
# OEIS A237053: shortest run `n+1, …, n+k` with a subset sum making `n` prime

Source: https://oeis.org/A237053
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest number `k` such that some subset of `{n+1, …, n+k}` can be summed and
added to `n` to produce a prime (offset 0: `2, 1, 0, 0, 3, 0, 1, 0, 1, 1, 3, …`; `a(n) = 0` iff
`n` is prime, taking the empty subset; e.g. `6 + 7 = 13`, so `a(6) = 1`). The entry states the
conjecture: every nonnegative integer except `2` occurs infinitely often in the sequence.

Conventions:
* `a n` is the infimum of the admissible `k`. The set of admissible `k` is never empty (for
  `n = 0`, `0 + 2` is prime; for `n ≥ 1`, Bertrand's postulate gives a prime `p` with
  `2n < p ≤ 4n`, and the one-element subset `{p - n}` with `n < p - n ≤ 3n` works), so this
  infimum is the entry's minimum.
-/

namespace OMA.S_oeis_a237053

/-- Some subset of `{n+1, …, n+k}` sums, together with `n`, to a prime. -/
def Admissible (n k : ℕ) : Prop :=
  ∃ s ⊆ Finset.Icc (n + 1) (n + k), (n + ∑ m ∈ s, m).Prime

/-- A237053: the smallest admissible `k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | Admissible n k}

/-- The conjecture stated in the entry: every value `v ≠ 2` is taken by `a` infinitely often. -/
theorem main : ∀ v : ℕ, v ≠ 2 → {n : ℕ | a n = v}.Infinite := by
  sorry

end OMA.S_oeis_a237053
