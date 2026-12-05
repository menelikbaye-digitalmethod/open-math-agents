import OMAStatements.S_oeis_a172495
-- Problem oeis-a172495, shorter proof
-- Credit: @yongukpark
-- Proof: unfolding den, x and A078257, simp reduces it to the denominator of n plus a fraction.
open OMA.S_oeis_a172495 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172495.main := by
  simp [den, A078257, x]
