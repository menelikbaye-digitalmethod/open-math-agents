import OMAStatements.S_oeis_a225663

-- The base-five digits of 1976724 contain two copies of each digit.
-- At step 9 the vector is [0,2,1]. Step 10 starts the six-cycle at [1,1,1].
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225663.main) := by
  intro h
  have odd := h 1976724 10 (by unfold OMA.S_oeis_a225663.hasPreperiod; decide +kernel) (by decide)
  exact (by decide : ¬ Odd (10 : ℕ)) odd
