import Mathlib

/-!
# OEIS A395056: omitting terms of `1, 2, 3, 5, 7, 11, …` to hit `n`

Source: https://oeis.org/A395056
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `h_1 = 1, h_2 = 2, h_3 = 3, h_4 = 5, …` be A008578 (`1` followed by the primes). `a(n)` is the
minimum, over all `k ≥ 1`, of the number of terms omitted from `h_1, …, h_k` so that the remaining
terms sum to `n` (offset 1: `0, 1, 0, 1, 1, 0, 2, 1, …`; e.g. `a(7) = 2`: `1 + 2 + 3 + 5 = 11`, and
omitting `1, 3` leaves `2 + 5 = 7`). The entry states the conjecture: `a(n) ≤ 3` for all `n ≥ 2`
(verified for `n ≤ 10^7`).

Conventions:
* Here `h i` is indexed from `0`: `h 0 = 1` and `h (i + 1) = Nat.nth Nat.Prime i`, so the first
  `k` terms are `h 0, …, h (k - 1)`.
* `a(n) ≤ 3` means: for some `k`, omitting a set `S` of at most `3` of the first `k` terms leaves
  terms summing to `n`.
-/

namespace OMA.S_oeis_a395056

/-- A008578, indexed from `0`: `1, 2, 3, 5, 7, 11, …`. -/
noncomputable def h : ℕ → ℕ
  | 0 => 1
  | i + 1 => Nat.nth Nat.Prime i

/-- The conjecture stated in the entry: for every `n ≥ 2`, `n` is the sum of the first `k` terms
of A008578 with at most `3` of them omitted, for some `k`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, ∃ S ⊆ Finset.range k, S.card ≤ 3 ∧
    ∑ i ∈ Finset.range k \ S, h i = n := by
  sorry

end OMA.S_oeis_a395056
