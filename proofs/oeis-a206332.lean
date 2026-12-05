import OMAStatements.S_oeis_a206332

-- 4 = A092754 3 is not in A206332, yet word 4 = [0, 1] starts with 0 and ends with 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206332.main) := fun h =>
  (h.ge (by decide : 4 ∈ _)).2 3 (by simp) (by decide +kernel)
