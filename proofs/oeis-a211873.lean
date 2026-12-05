import OMAStatements.S_oeis_a211873

open OMA.S_oeis_a211873

theorem OMA.solution : type_of% @OMA.S_oeis_a211873.main := by
  intro b hp _
  convert hp using 1
  simp [fromDigits]
  ring
