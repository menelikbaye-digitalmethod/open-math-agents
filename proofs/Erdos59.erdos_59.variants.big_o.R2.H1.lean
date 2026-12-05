import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R2.H1 := by
  unfold OMA.R_Erdos59_erdos_59_variants_big_o_R2.H1
  intro h k H hH
  obtain ⟨C, hC, hev⟩ := h k H hH
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  filter_upwards [hev] with n hn
  have e : (2 : ℝ) ^ ((C : ℝ) * (SimpleGraph.extremalNumber n H : ℝ)) =
      (2 : ℝ) ^ (C * SimpleGraph.extremalNumber n H) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [e]
  exact_mod_cast hn
