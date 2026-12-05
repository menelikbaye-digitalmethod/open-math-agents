import OMAStatements.S_mo_277517

open OMA.S_mo_277517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517.main) := by
  intro h
  have hc := h 2 (by decide)
  rw [show mobiusCorrection 2 = 5 / 2 by decide +kernel] at hc
  exact (by decide +kernel : ¬ ((5/2 : ℚ).den = 1)) hc
