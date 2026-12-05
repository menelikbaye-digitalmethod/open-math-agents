import OMAStatements.S_mo_455028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455028.main := by
  intro Alg Representable Schema Sentence instances models fixed uniform
  obtain ⟨book, h⟩ := uniform
  exact fixed 3 (by norm_num) ⟨book, h 3⟩
