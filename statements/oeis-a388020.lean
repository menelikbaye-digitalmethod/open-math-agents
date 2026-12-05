import Mathlib

/-!
# A388020: twice the odd primitive abundant numbers

Source: https://oeis.org/A388020
Related definitions: https://oeis.org/A023197 and https://oeis.org/A006038
Credit: @retiredrats
-/

namespace OMA.S_oeis_a388020

/-- Sum of the positive divisors. -/
def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- No proper divisor meets the same nondeficiency threshold. -/
def inA388020 (n : ℕ) : Prop :=
  n % 4 = 2 ∧ 3 * n ≤ sigma n ∧
    ∀ d ∈ n.properDivisors, sigma d < 3 * d

/-- Odd abundant numbers with no abundant proper divisor. -/
def inA006038 (m : ℕ) : Prop :=
  Odd m ∧ 2 * m < sigma m ∧
    ∀ d ∈ m.properDivisors, sigma d ≤ 2 * d

/-- Both sequences list their qualifying integers in increasing order. -/
theorem main : ∀ n : ℕ, inA388020 n ↔ ∃ m : ℕ, inA006038 m ∧ n = 2 * m := by
  sorry

end OMA.S_oeis_a388020
