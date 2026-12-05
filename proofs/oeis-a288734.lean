import OMAStatements.S_oeis_a288734

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288734.main) := fun H => by
  have h := H.2 1 2 ⟨0, [true], [false, false], rfl, rfl, rfl⟩
  norm_num at h
