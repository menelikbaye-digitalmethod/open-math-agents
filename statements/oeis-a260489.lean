import Mathlib.Data.Nat.Nth

/-!
# The difference between three times the index and the terms of A260488

A260488 starts at zero and then lists the numbers of the form
`2^e * (6*k+1)` in increasing order. A260489 subtracts each term
from three times its index, using signed integer subtraction.

Franklin T. Adams-Watters conjectured that these differences are nonnegative
and unbounded. Peter Munn gave an argument for nonnegativity in 2023.

Sources: https://oeis.org/A260489 and https://oeis.org/A260488
Credit: @NoahThatsWack
-/

namespace OMA.S_oeis_a260489

def positiveTerm (m : ℕ) : Prop := ∃ e k : ℕ, m = 2 ^ e * (6 * k + 1)

noncomputable def term : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.nth positiveTerm i

noncomputable def a (i : ℕ) : ℤ := 3 * (i : ℤ) - term i

theorem main : (∀ i : ℕ, 0 ≤ a i) ∧ (∀ B : ℕ, ∃ i : ℕ, (B : ℤ) < a i) := by
  sorry

end OMA.S_oeis_a260489
