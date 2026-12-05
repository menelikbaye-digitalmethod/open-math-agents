import OMAStatements.S_oeis_a267186
import Mathlib

open OMA.S_oeis_a267186 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267186.main) := by
  rintro ⟨h, -⟩
  have := h 6 (by norm_num)
  simp [a, T] at this
