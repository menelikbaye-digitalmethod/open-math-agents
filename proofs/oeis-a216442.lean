import OMAStatements.S_oeis_a216442

theorem OMA.solution : type_of% @OMA.S_oeis_a216442.main := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 17+5^k)
  · exact fun _ _ h => Nat.pow_right_injective (by simp) (Nat.add_left_cancel h)
  · refine fun k => ⟨3,2,k,4,0,k,?_⟩
    norm_num
