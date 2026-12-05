import Mathlib

/-!
# Can exp(W(sqrt(ln(sqrt n)))) be an integer?

Source: https://mathoverflow.net/questions/409244
Credit: @JeremyDevs

Question (MathOverflow 409244, 2021). Let `W(z)` be the Lambert `W` function and `n` a positive
integer. Is it possible that `exp(W(√(ln √n)))` is an integer? As the source explains,
`exp(W(z)) = k` for a positive integer `k` exactly when `z = k ln k`, so with `z = √(ln √n)` the
question becomes: can `ln(n) = 2 k^2 ln^2(k)` have an integer solution? (For `n = 1` this is
clear, with `k = 1`.)

`main` states that there is no solution with `n > 1`.

Conventions:
* The statement is the equation `ln n = 2 k^2 (ln k)^2` derived in the source, for natural
  numbers `n > 1` and `k ≥ 1`, with the real logarithm `Real.log`.
-/

namespace OMA.S_mo_409244

/-- There are no integers `n > 1` and `k ≥ 1` with `ln n = 2 k^2 (ln k)^2`. -/
theorem main : ¬ ∃ n k : ℕ, 1 < n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2 := by
  sorry

end OMA.S_mo_409244
