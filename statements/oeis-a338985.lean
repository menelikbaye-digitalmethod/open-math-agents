import Mathlib

/-!
# OEIS A338985: `2n` consecutive primes whose sum is an oblong number

Source: https://oeis.org/A338985
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the first prime `p` such that the sum of `2n` consecutive primes starting at `p` is an
oblong number, or `0` if there is no such `p` (offset 1: `5, 13, 3, 13, 37, 137, 139, …`; e.g.
`13 + 17 + 19 + 23 = 72 = 8 · 9`, so `a(2) = 13`). The entry states the conjecture: all
`a(n) > 0`.

Conventions:
* An oblong number is one of the form `m (m + 1)`.
* The primes are enumerated as `Nat.nth Nat.Prime i` (`i = 0, 1, …`); the `2n` consecutive primes
  starting at the `i`-th prime are those with indices `i, …, i + 2n - 1`.
* `a(n) > 0` for `n ≥ 1` means that some such sum is oblong.
-/

namespace OMA.S_oeis_a338985

/-- The sum of the `k` consecutive primes starting with the `i`-th prime (from `i = 0`). -/
noncomputable def consecSum (i k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, Nat.nth Nat.Prime (i + j)

/-- The conjecture stated in the entry: for every `n ≥ 1` some sum of `2n` consecutive primes is
oblong. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i m : ℕ, consecSum i (2 * n) = m * (m + 1) := by
  sorry

end OMA.S_oeis_a338985
