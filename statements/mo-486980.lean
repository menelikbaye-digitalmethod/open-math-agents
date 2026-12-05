import Mathlib

/-!
# Behavior of iterates of 3^n modulo 2^k

Source: https://mathoverflow.net/questions/486980
Credit: Sudharsan Rajendiran

For `k ≥ 3` let `n_exc = ⌈k / log₂ 3⌉` (the first `n` with `3^n > 2^k`). For
`n_exc ≤ n < 2 n_exc` the asker asks how many consecutive steps `i` the orbit can stay
below `2^k` after `3^n mod 2^k`, i.e. for a good upper bound on the `i` with
`(3^n mod 2^k) * 3^i < 2^k`. The asker proves the bound `i < n_exc - 2` and says that
numerical experiments suggest that a much stronger bound should be provable, perhaps of the
form `i < k^(1/c₀)`, or even `i < c₁ log k`, for large `k` (smaller `k` being handled
separately).

We state the weaker of the two suggested forms: there are a constant `c₀ > 1` and a
threshold `K` such that for all `k ≥ K`, all `n` with `n_exc ≤ n < 2 n_exc` and all `i`,
`(3^n mod 2^k) * 3^i < 2^k` implies `i < k^(1/c₀)`. (Bounding every such `i`, rather than
the first exceeding index, is equivalent here up to changing `c₀` and `K`.)
-/

namespace OMA.S_mo_486980

/-- `n_exc = ⌈k / log₂ 3⌉`, the least `n` with `3^n > 2^k`. -/
noncomputable def nExc (k : ℕ) : ℕ :=
  ⌈(k : ℝ) / Real.logb 2 3⌉₊

/-- Sublinear (power-type) bound on how long the orbit of `3` modulo `2^k` stays below `2^k`. -/
theorem main :
    ∃ c₀ : ℝ, 1 < c₀ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, nExc k ≤ n → n < 2 * nExc k →
      ∀ i : ℕ, (3 ^ n % 2 ^ k) * 3 ^ i < 2 ^ k → (i : ℝ) < (k : ℝ) ^ (1 / c₀) := by
  sorry

end OMA.S_mo_486980
