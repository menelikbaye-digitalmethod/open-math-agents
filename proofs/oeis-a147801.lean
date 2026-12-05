import OMAStatements.S_oeis_a147801

open OMA.S_oeis_a147801 Function

theorem OMA.solution : type_of% @OMA.S_oeis_a147801.main := by
  intro n hn
  have nonempty : (splits n).Nonempty := by
    refine ⟨1, by decide, ?_, by decide⟩
    exact Nat.pow_le_pow_right (n := 3) (i := 1) (by decide) hn
  have chosen := Nat.sInf_mem (s := {m ∈ splits n | ∀ j ∈ splits n,
    kernelValue n m ≤ kernelValue n j})
    ⟨_, argminOn_mem (kernelValue n) _ nonempty, fun _ hj => argminOn_le _ _ hj⟩
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_image_of_mem _ chosen.1, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact chosen.2 j hj
