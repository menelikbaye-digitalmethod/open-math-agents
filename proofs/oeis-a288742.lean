import OMAStatements.S_oeis_a288742

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288742.main) := fun H => by
  have h := H.2 3 6 ⟨0, [false, true, false, true, true], [false, false], rfl, rfl, rfl⟩
  norm_num at h
