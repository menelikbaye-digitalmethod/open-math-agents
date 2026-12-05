import OMAStatements.S_mo_461248

-- Encode the existing sign-vector witnesses by their positive-coordinate masks and verify all seven sizes.
theorem OMA.solution : type_of% @OMA.S_mo_461248.main := by
  intro n lo hi
  let signs (mask : ℕ) (i : Fin n) : ℤ := if mask.testBit i.val then 1 else -1
  refine ⟨signs ([0, 1, 2, 6, 12, 28, 52, 116].getD n 0), signs ([0, 1, 2, 6, 11, 26, 49, 116].getD n 0), signs ([0, 1, 0, 6, 10, 26, 46, 116].getD n 0), ?_⟩
  interval_cases n <;> decide +kernel
