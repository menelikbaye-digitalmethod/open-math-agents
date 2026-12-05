import OMAStatements.S_oeis_a071282

open OMA.S_oeis_a071282 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071282.main := by
  intros; simp [expandStream, S_oeis_a071282.peirce, denominatorAt]; grind
