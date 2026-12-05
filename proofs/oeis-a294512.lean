import OMAStatements.S_oeis_a294512

-- Credit: @uchiha-asha
-- The identity fails at n = 164; the kernel evaluates both sides.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294512.main) := fun h =>
  absurd (h 164) (by decide +kernel)
