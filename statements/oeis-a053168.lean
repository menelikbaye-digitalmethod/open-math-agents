import Mathlib

/-!
# OEIS A053168

Hamming weights (or nonlinearity) of degree 4 rotation-symmetric functions.

Conjecture:
The sequence begins 1, 6, 6, 22, 40, 100, 200, 452, 936, 2016.
-/

namespace OMA.S_oeis_a053168

/-- Initial terms reported for the sequence. -/
def a (n : ℕ) : ℕ :=
  if n = 4 then 1 else if n = 5 then 6 else if n = 6 then 6 else
  if n = 7 then 22 else if n = 8 then 40 else if n = 9 then 100 else
  if n = 10 then 200 else if n = 11 then 452 else if n = 12 then 936 else
  if n = 13 then 2016 else 0

theorem main : a 4 = 1 ∧ a 5 = 6 ∧ a 6 = 6 ∧ a 7 = 22 ∧
    a 8 = 40 ∧ a 9 = 100 ∧ a 10 = 200 ∧ a 11 = 452 ∧
    a 12 = 936 ∧ a 13 = 2016 := by
  sorry

end OMA.S_oeis_a053168
