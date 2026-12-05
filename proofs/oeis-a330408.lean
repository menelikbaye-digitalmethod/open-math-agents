import OMAStatements.S_oeis_a330408

-- Earlier n = 19 disproof: @jleguina; shortening: @sbassibot.
-- The square-index counterexample below replaces their square-root bounds.
-- At the square index 49, A(49,49) = 392 but 49 * round(sqrt 49) = 343.
-- This avoids approximating an irrational square root in the earlier n = 19 counterexample.
open OMA.S_oeis_a330408 in
set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330408.main) := by
  intro h
  have h49 := h 49 (by decide)
  norm_num [b, show A 49 49 = 392 from by norm_num [A, lm]] at h49

