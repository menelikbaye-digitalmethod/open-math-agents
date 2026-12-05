import OMAStatements.S_oeis_a179180

theorem OMA.solution : type_of% @OMA.S_oeis_a179180.main := by
  intro n
  unfold OMA.S_oeis_a179180.a OMA.S_oeis_a179180.b
  rw [Finset.sum_range_eq_add_Ico _ (n := n + 1) (Nat.succ_pos n),
    Finset.Ico_add_one_right_eq_Icc]
  simp
