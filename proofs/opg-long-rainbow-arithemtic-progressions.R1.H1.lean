import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, h⟩
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  refine ⟨1 / (a : ℝ), (b : ℝ) + 1, by positivity, by positivity, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k hk
  have h1R : (k : ℝ) ^ 2 ≤ (a : ℝ) * (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) := by
    exact_mod_cast h1
  have h2R : (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ≤ (b : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast h2
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ haR]
    linarith
  · nlinarith [sq_nonneg (k : ℝ)]
