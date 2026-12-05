import OMAReductions.R_Erdos1035_erdos_1035_R2
-- Step Erdos1035.erdos_1035.R2.H1: hypothesis H1 of reduction Erdos1035.erdos_1035.R2
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R2.H1 := by
  rintro ⟨m, hm⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  intro n G _ hdeg
  apply hm n G
  intro v
  have hv : (1 - 1 / ((m : ℝ) + 1)) * 2 ^ n < (G.degree v : ℝ) := hdeg v
  have e1 : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := mul_one_div_cancel hm1.ne'
  have e2 : ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * 2 ^ n) = (m : ℝ) * 2 ^ n := by
    have e3 : ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * 2 ^ n) =
        (((m : ℝ) + 1) - ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1))) * 2 ^ n := by ring
    rw [e3, e1]
    ring
  have h3 := mul_lt_mul_of_pos_left hv hm1
  rw [e2] at h3
  have h4 : ((m * 2 ^ n : ℕ) : ℝ) < (((m + 1) * G.degree v : ℕ) : ℝ) := by
    push_cast
    exact h3
  exact_mod_cast h4
