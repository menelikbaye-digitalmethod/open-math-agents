import OMAStatements.S_oeis_a396804
open OMA.S_oeis_a396804

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396804.main) := by
  intro h
  obtain ⟨m, hm, _⟩ := h 5 (by decide)
  rw [(show a396804 5 = 41005 by decide +kernel)] at hm
  norm_cast at hm
  omega
