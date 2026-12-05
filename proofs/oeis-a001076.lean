import OMAStatements.S_oeis_a001076

open OMA.S_oeis_a001076 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001076.main := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    simp [A001076, A001077] at *
    linarith
