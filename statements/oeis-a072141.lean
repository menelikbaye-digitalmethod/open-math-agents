import Mathlib

/-!
# OEIS A072141: an unattainable reverse-and-subtract period

Source: https://oeis.org/A072141

A072141 lists the positive integers of exact period two under decimal reverse and
subtract. The comments conjecture that there is a period length that no cycle
realizes. The reversal uses the ordinary decimal expansion, so reversing a number
with trailing zeros drops those zeros. The map sends `n` to the absolute difference
between `n` and its reversal. Period one is realized by zero.
-/

namespace OMA.S_oeis_a072141

/-- Decimal reverse and subtract on nonnegative integers. -/
def step (n : ℕ) : ℕ :=
  let reversed := Nat.ofDigits 10 (Nat.digits 10 n).reverse
  n - reversed + (reversed - n)

/-- The first strictly positive return time of `n` is `k`. -/
def ExactPeriod (n k : ℕ) : Prop :=
  (step^[k]) n = n ∧ ∀ j : ℕ, 0 < j → j < k → (step^[j]) n ≠ n

/-- Some period length greater than one is absent. -/
theorem main : ∃ k : ℕ, 1 < k ∧ ∀ n : ℕ, ¬ ExactPeriod n k := by
  sorry

end OMA.S_oeis_a072141
