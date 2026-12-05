import OMAStatements.S_oeis_a288735

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288735.main) := fun H => by
  have h := H.2 1 1 ⟨0, [], [false, false, false], rfl, rfl, rfl⟩
  norm_num at h
