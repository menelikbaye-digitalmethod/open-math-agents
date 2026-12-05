import OMAStatements.S_oeis_a362534

-- Disproof: at n = 19, g 19 = 215955/2^17 but f 19 / g 19 = 92378/43191, so num (g 19) ≠ den (f/g).

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362534.main) := by
  intro h
  exact absurd (h 19 (by decide)) (by decide +kernel)
