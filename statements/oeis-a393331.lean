import Mathlib

/-!
# A393331: digit proportions of 2^k versus the uniform distribution

Source: https://oeis.org/A393331
Credit: @jarrettbranch

A393331 lists the nonnegative integers `k` such that the Euclidean distance between the vector of
proportions of the digits 0-9 in `2^k` and the uniform distribution `(1/10, ..., 1/10)` sets a new
minimum: `0, 4, 7, 10, 14, 20, 29, 113, ...`. The entry records: *Conjecture: The digit
proportions in 2^k can get arbitrarily close to, but not equal to, the uniform distribution.*

Conventions:
* The proportion of the digit `d` in `2^k` is (number of occurrences of `d` among the decimal digits
  of `2^k`) / (number of digits of `2^k`), using `Nat.digits 10`.
* `dist k` is the Euclidean distance `sqrt (∑_{d=0}^{9} (proportion_d - 1/10)^2)`.
* `main` is the conjunction of "never equal" (`dist k ≠ 0` for all `k`) and "arbitrarily close"
  (for every `ε > 0` some `k` has `dist k < ε`).
-/

namespace OMA.S_oeis_a393331

/-- The proportion of the digit `d` among the decimal digits of `2^k`. -/
noncomputable def proportion (k d : ℕ) : ℝ :=
  ((Nat.digits 10 (2 ^ k)).count d : ℝ) / ((Nat.digits 10 (2 ^ k)).length : ℝ)

/-- The Euclidean distance between the digit proportions of `2^k` and the uniform distribution. -/
noncomputable def dist (k : ℕ) : ℝ :=
  Real.sqrt (∑ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2)

/-- OEIS A393331 conjecture: the digit proportions of `2^k` are never exactly uniform, but come
arbitrarily close to uniform. -/
theorem main : (∀ k : ℕ, dist k ≠ 0) ∧ (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, dist k < ε) := by
  sorry

end OMA.S_oeis_a393331
