import OMAStatements.S_oeis_a288731

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288731.main) := fun H => by
  have h := H.2 2 4 ⟨1, [false, false, true], [false, true, true, false, false, false], rfl, rfl, rfl⟩
  norm_num at h
