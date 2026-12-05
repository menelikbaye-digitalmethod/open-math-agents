import OMAStatements.S_oeis_a267877

-- The recurrence counterexample at n = 5 is documented in the statement
-- by @caa1982 and in #22362. Lean computes it directly from the Rule 233 definition.

open OMA.S_oeis_a267877 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267877.main) := by
  intro h
  exact (by decide : ¬ ((a 5 : ℤ) = 5 * a 4 - 4 * a 3)) (h.1 5 (by decide))
