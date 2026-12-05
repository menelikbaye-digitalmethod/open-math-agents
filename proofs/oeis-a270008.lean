import OMAStatements.S_oeis_a270008

open OMA.S_oeis_a270008 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270008.main) := by
  rintro ⟨formula, -, -, recurrence, -⟩
  -- The closed form gives a(7) = 404, while the recurrence at 7 gives 403.
  have f (n : ℕ) := formula (n + 1) (by omega)
  have h0 : a 0 = 1 := by decide +kernel
  have h1 := f 0
  have h2 := f 1
  have h3 := f 2
  have h4 := f 3
  have h5 := f 4
  have h6 := f 5
  have h7 := f 6
  have hrec := recurrence 7 (by decide)
  norm_num at h1 h2 h3 h4 h5 h6 h7 hrec
  qify at h0 hrec
  linarith
