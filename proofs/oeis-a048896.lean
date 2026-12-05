import OMAStatements.S_oeis_a048896

/-! At n = 1, A048896 is 1, whereas the factorial sum recorded by
Stefano Spezia (OEIS A048896, August 20, 2026) is 1/48 + 1/30 = 13/240.
This counterexample concerns the third formula in the registered conjunction. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a048896.main) := by
  intro h
  have hw := h.2.2 1
  revert hw
  decide +kernel
