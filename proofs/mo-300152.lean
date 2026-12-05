import OMAStatements.S_mo_300152

-- Original counterexample: @cclyles. Check the monotone step sequence directly.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300152.main) := by
  intro h
  have key := h 2 (fun i => if i ≤ 1 then 1 else 1 / 2) (by
    intro i
    split_ifs <;> norm_num) (by
    intro a b hab
    dsimp only
    split_ifs <;> norm_num at *
    omega)
  norm_num [Finset.sum_Icc_succ_top, Nat.choose] at key
