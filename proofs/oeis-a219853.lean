import OMAStatements.S_oeis_a219853
import Mathlib

/-!
# A219853: the conjectured package is inconsistent

The generating-function clause at `n = 7` says
`sequence 7 - 3 * sequence 6 + 3 * sequence 5 - sequence 4 = numerator 7 = 2`,
while the recurrence clause at `k = 1` says that the same expression is `0`.
So the conjunction is false whatever the sequence is: no term has to be computed.
-/

open OMA.S_oeis_a219853 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219853.main) := by
  rintro ⟨g, r⟩
  have g := g 7
  simp [lag, numerator] at g
  linarith [r 1]
