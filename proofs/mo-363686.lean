import OMAStatements.S_mo_363686

-- Original accepted disproof by @marcusbuffett (#57507).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363686.main) := by
  intro h
  have hc := h 12 2 6 4 3 4 5 10
  revert hc
  decide +kernel
