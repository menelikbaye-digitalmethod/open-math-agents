import OMAStatements.S_mo_333523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333523.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> decide +kernel
