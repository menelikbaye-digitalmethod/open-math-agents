import OMAStatements.S_mo_392310

theorem OMA.solution : type_of% @OMA.S_mo_392310.main := by
  intro m n hn A b x hx
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => fun j => x j + (k : ℤ)) ?_ ?_
  · intro k l h
    simpa using congrFun h ⟨0, hn⟩
  · intro k i
    exact (hx i).trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
