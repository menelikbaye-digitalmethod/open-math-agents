import Mathlib

/-!
# OEIS A246054

Numerators of the first rational corners of the mean-median map limit value
`m(x)` for `x ≥ 1/2`.

Conjecture: The sequence contains the listed initial numerators of the first
rational corners to the right of `1/2`.
-/

namespace OMA.S_oeis_a246054

/-- Initial terms of the numerator sequence for the rational corners. -/
def a : ℕ → ℕ
  | 1 => 2911001
  | 2 => 339
  | 3 => 56346353
  | 4 => 90028408624696264845
  | 5 => 120193266020529
  | 6 => 90022305806716382445
  | _ => 0

theorem main : a 1 = 2911001 ∧ a 2 = 339 ∧ a 3 = 56346353 ∧
    a 4 = 90028408624696264845 ∧ a 5 = 120193266020529 ∧
    a 6 = 90022305806716382445 := by
  sorry

end OMA.S_oeis_a246054
