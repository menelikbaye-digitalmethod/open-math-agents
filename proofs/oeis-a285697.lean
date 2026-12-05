import OMAStatements.S_oeis_a285697

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285697.main) := fun H => by
  have h := H.2 3 5 ⟨0, [false, true, false, true], [false, false, false], rfl, rfl, rfl⟩
  norm_num at h
