import OMAStatements.S_mo_299756
open OMA.S_mo_299756 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_299756.main := fun m =>
  ⟨fun ⟨x, h⟩ => ⟨!![x, 0; 0, 1], by simp [← h, diagMap, mul_fin_two]⟩,
    fun ⟨X, h⟩ => ⟨X.det, by simpa [diagMap] using congrArg det h⟩⟩
