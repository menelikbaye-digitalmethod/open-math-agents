import OMAReductions.R_erdos_870_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_870_R1.H1 := by
  unfold OMA.R_erdos_870_R1.H1
  intro h k hk
  obtain ⟨m, hm⟩ := h k hk
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun A hA hev => hm A hA ?_⟩
  filter_upwards [hev] with n hn
  rw [one_div_mul_eq_div, div_le_iff₀ hm1] at hn
  linarith [mul_comm ((m : ℝ) + 1) (OMA.S_erdos_870.r A k n : ℝ)]
