import OMAStatements.S_oeis_a002449

open OMA.S_oeis_a002449 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002449.main := by
  have shift (k i : ℕ) : H k i = c (k + 1) (2 * i) := by
    induction k generalizing i with
    | zero => simp [H, c]
    | succ k ih => simp [H, c, ih]
  intro n _
  rw [shift]
  simp [a, c]
