import OMAStatements.S_oeis_a288737

import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288737.main) := fun H => by
  have h := H.2 2 4 ⟨0, [false, true, true], [false, false], rfl, rfl, rfl⟩
  norm_num at h
