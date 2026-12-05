import OMAStatements.S_oeis_a334184

-- Michael De Vlieger's counterexample at 57 has a valley at level 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334184.main) := by
  intro h
  obtain ⟨peak, rising, falling⟩ := h 57 (by decide)
  by_cases hp : peak ≤ 2
  · have bad := falling 3 (by omega)
    revert bad
    decide +kernel
  · have bad := rising 2 (by omega)
    revert bad
    decide +kernel
