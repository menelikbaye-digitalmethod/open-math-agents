import OMAReductions.R_oeis_a120123_R1

-- Step oeis-a120123.R1.H1: hypothesis H1 of reduction oeis-a120123.R1

/-! digits of 139968 are 1,3,9,9,6,8: product 11664 = 2^4*3^6, sum 36; evaluate totients. -/

theorem OMA.solution : OMA.R_oeis_a120123_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  show 139968 = (Nat.digits 10 139968).prod * Nat.totient (Nat.digits 10 139968).sum
  have hd : Nat.digits 10 139968 = [8, 6, 9, 9, 3, 1] := by norm_num
  have ht : Nat.totient 36 = 12 := by decide
  rw [hd]
  norm_num [ht]
