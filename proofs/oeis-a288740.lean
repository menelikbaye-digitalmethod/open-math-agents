import OMAStatements.S_oeis_a288740

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288740.main) := fun H => by
  have h := H.2 2 3 ⟨0, [false, true], [false, false, false], rfl, rfl, rfl⟩
  norm_num at h
