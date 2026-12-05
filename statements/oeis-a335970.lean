import Mathlib

/-!
# OEIS A335970: Rees' conjecture on Wendt determinants

Source: https://oeis.org/A335970
Credit: @grokbotmath

The Wendt determinant `W(k)` (OEIS A048954) is the determinant of the `k × k` circulant
matrix whose first row is `binomial(k, 0), binomial(k, 1), …, binomial(k, k-1)`.

A335970(n) is the least index `k` such that the prime `k * p + 1` (with `p = prime(n)`)
divides `W(k)`, where indices with `W(k) = 0` (exactly the multiples of 6, per A048954) are
skipped, as the data shows (for `p = 3` the value is `10`, not `6`). For `p = 2` it is
`k = 3`, since `7 = 3 * 2 + 1` is prime and `7 ∣ W(3) = 28`, while `W(1) = 1` and `W(2) = -3` are not divisible by `3` and `5`.

Conjecture (Michael B Rees, quoted in the entry): for every prime `p` such an index exists,
i.e. there is `k ≥ 1` with `W(k) ≠ 0`, `k * p + 1` prime and `k * p + 1 ∣ W(k)`.
-/

namespace OMA.S_oeis_a335970

/-- The Wendt determinant `W(k)`: determinant of the circulant matrix of `binomial(k, i)`,
`0 ≤ i < k` (OEIS A048954). -/
def wendt (k : ℕ) : ℤ :=
  (Matrix.circulant (fun i : Fin k => ((k.choose (i : ℕ) : ℕ) : ℤ))).det

/-- Rees' conjecture: for every prime `p` there is an index `k ≥ 1` with `W(k) ≠ 0` such that
`k * p + 1` is prime and divides the Wendt determinant `W(k)`. -/
theorem main : ∀ p : ℕ, p.Prime →
    ∃ k : ℕ, 0 < k ∧ wendt k ≠ 0 ∧ (k * p + 1).Prime ∧ ((k * p + 1 : ℕ) : ℤ) ∣ wendt k := by
  sorry

end OMA.S_oeis_a335970
