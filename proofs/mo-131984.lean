import OMAStatements.S_mo_131984

theorem OMA.solution : type_of% @OMA.S_mo_131984.main := by
  intro N K h _ A _ b _
  have : NeZero K := ⟨by omega⟩
  refine ⟨0, fun _ => 2 * (b : ℂ), ?_, by simp⟩
  ext i j
  by_cases h : i = j <;> simp [h]
