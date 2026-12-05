import Mathlib

/-!
# OEIS A290012: smallest prime `p` with `p² ≥ Σ_{k ≤ n} prime(k)²`

Source: https://oeis.org/A290012
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest prime number `p` satisfying `p² ≥ Σ_{1 ≤ k ≤ n} prime(k)²` (offset 1:
`2, 5, 7, 11, 17, 23, 29, 37, 41, 53, …`; e.g. `2² + 3² + 5² + 7² + 11² = 208 < 17²`, so
`a(5) = 17`). The entry states the conjecture: the only twin prime pair in the sequence is
`(5, 7)`.

Conventions:
* `prime(k)` is `Nat.nth Nat.Prime (k - 1)`, so `prime(1) = 2`; the indices are `n ≥ 1`.
* `a n` is the infimum of the admissible primes (the set is nonempty, there being arbitrarily
  large primes, so this is the entry's minimum).
* A twin prime pair in the sequence is a pair of terms `p` and `p + 2` (both terms are then
  primes); the conjecture says that this happens only for `p = 5`.
-/

namespace OMA.S_oeis_a290012

/-- `Σ_{1 ≤ k ≤ n} prime(k)²`. -/
noncomputable def sumSq (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, Nat.nth Nat.Prime k ^ 2

/-- A290012: the smallest prime `p` with `p² ≥ Σ_{k ≤ n} prime(k)²`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ sumSq n ≤ p ^ 2}

/-- The conjecture stated in the entry: if `p` and `p + 2` are both terms, then `p = 5`. -/
theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a n = a m + 2 → a m = 5 := by
  sorry

end OMA.S_oeis_a290012
