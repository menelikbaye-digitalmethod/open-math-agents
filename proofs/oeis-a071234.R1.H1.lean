import OMAReductions.R_oeis_a071234_R1

-- Step oeis-a071234.R1.H1: hypothesis H1 of reduction oeis-a071234.R1
-- Credit: @hey-dmitri. Shortened from the proof by @loopstudioapp.
-- The three cases n = 0, 1, 2 (2n + 1 = 1, 3, 5) have the witnesses 11, 3, 5.

open OMA.S_oeis_a071234 in
theorem OMA.solution : OMA.R_oeis_a071234_R1.H1 := by
  intro n hn
  interval_cases n <;> [use 11; use 3; use 5] <;> norm_num [BeginsAndEndsWith, msbDigits]
