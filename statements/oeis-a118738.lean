import Mathlib

/-!
# OEIS A118738: number of ones in the binary expansion of `5^n`

Source: https://oeis.org/A118738
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the binary weight (number of ones in the binary expansion) of `5^n` (offset 0:
`1, 2, 3, 6, 5, 6, 7, 8, 12, 13, …`; e.g. `5^2 = 25 = 11001₂` has `3` ones). The entry states the
conjecture (M. F. Hasler, 2024)

  `a(n)/n → log_4(5) = 1.160964…` as `n → ∞`.

Conventions:
* The binary weight of `m` is the sum of the base-2 digits of `m`, `(Nat.digits 2 m).sum`
  (the digits are `0` or `1`, so the sum counts the ones).
* `log_4(5)` is `Real.logb 4 5 = log 5 / log 4`, and the limit is taken over the natural
  numbers `n → ∞` (`atTop`) of the real quotient `a(n) / n`.
-/

namespace OMA.S_oeis_a118738

open Filter Topology

/-- A118738: the number of ones in the binary expansion of `5^n`. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 2 (5 ^ n)).sum

/-- The conjecture stated in the entry: `a(n) / n → log_4(5)` as `n → ∞`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.logb 4 5)) := by
  sorry

end OMA.S_oeis_a118738
