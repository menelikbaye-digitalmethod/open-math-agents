import OMAStatements.S_oeis_a034171

-- Credit: @Ezekia1 for the counterexample. At p = 7 and n = 50 the two
-- residues modulo 49 are 31 and 17, and 50 is outside the exceptional range.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034171.main) := by
  intro h
  have congruence := h 7 50 (by decide) (by decide) (by decide) (by
    rintro ⟨m, k, hm, hk, hk', he⟩
    omega)
  revert congruence
  decide +kernel
