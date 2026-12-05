import OMAStatements.S_mo_351449

-- Counterexample: a = 0 and b = the nilpotent matrix with a single 1 in position (0, 1).
-- Since b^2 = 0, rho(b)^2 <= rho(b^2) = 0, so both spectral radii vanish, but a_01 = 0 is not e^{i phi} * 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351449.main) := fun h => by
  have := spectrum.spectralRadius_pow_le (𝕜 := ℂ) (.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ) 2 (by simp)
  simpa using ((h 2 0 (.single 0 1 1) (by simp) (by simp_all [sq, -Complex.coe_algebraMap])).choose_spec.2 0 1).symm
