import OMAStatements.S_mo_47778

theorem OMA.solution : type_of% @OMA.S_mo_47778.main := by
  intro f _
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, contDiff_const,
    fun x y => by simp, fun x => by simp, fun x y => by simp⟩
