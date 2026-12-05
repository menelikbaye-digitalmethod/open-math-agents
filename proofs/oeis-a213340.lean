import OMAStatements.S_oeis_a213340

theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  refine ⟨by unfold OMA.S_oeis_a213340.esValue; omega,
    by unfold OMA.S_oeis_a213340.middleFactor; omega, ?_⟩
  simp only [OMA.S_oeis_a213340.esValue, OMA.S_oeis_a213340.middleFactor]
  push_cast
  have h1 : (5 + 8 * (t : ℚ) + 12 * k + 16 * k * t) ≠ 0 := by positivity
  have h2 : (2 + 3 * (t : ℚ) + 3 * k + 4 * k * t) ≠ 0 := by positivity
  have h3 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring
