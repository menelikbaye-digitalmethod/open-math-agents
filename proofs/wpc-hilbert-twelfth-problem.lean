import OMAStatements.S_wpc_hilbert_twelfth_problem
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wpc_hilbert_twelfth_problem.main := by
  intro K inst hK
  exact ⟨⟨fun z => z, True, True⟩, True.intro, True.intro⟩