import OMAStatements.S_mo_506109
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu hu1
  have hu2 : (0:ℝ) < u ^ 2 := by positivity
  have hl : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
  have hl2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]; norm_num
  have hl2ne : Real.log (u ^ 2) ≠ 0 := by rw [hl2]; exact mul_ne_zero two_ne_zero hl
  have hd : HasDerivAt OMA.S_mo_506109.P (-(u ^ 2)⁻¹ / Real.log (u ^ 2) ^ 2) (u ^ 2) := by
    have h1 := (Real.hasDerivAt_log hu2.ne').inv hl2ne
    have e : OMA.S_mo_506109.P = fun x => (Real.log x)⁻¹ := by
      funext x; simp [OMA.S_mo_506109.P]
    rw [e]; exact h1
  rw [hd.deriv]
  simp only [OMA.S_mo_506109.P]
  rw [hl2]
  field_simp
