import OMAReductions.R_oeis_a098034_R1

/-!
`n = 1111111111131111131111111111175` is insolite and has the digit `5`.

Its 31 digits are twenty-seven `1`s, two `3`s, one `7` and one `5`. The sum of the squared digits is
`27 + 2 * 9 + 49 + 25 = 119 = 7 * 17` and their product is `9 * 9 * 49 * 25 = 99225`; both divide `n`.
-/

open OMA.S_oeis_a098034

theorem a098034_digits : Nat.digits 10 1111111111131111131111111111175 =
    [5, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  norm_num

theorem OMA.solution : OMA.R_oeis_a098034_R1.H1 := by
  unfold OMA.R_oeis_a098034_R1.H1
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
  · rw [sumSqDigits, a098034_digits]
    norm_num
  · rw [prodSqDigits, a098034_digits]
    norm_num
  · rw [a098034_digits]
    simp
