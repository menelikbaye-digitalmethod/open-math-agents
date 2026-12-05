import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

-- Step Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨N, h⟩
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with x hx
  obtain ⟨p, h1, h2, hp⟩ := h (x - 1) (by omega)
  have e1 : x - 1 + 1 = x := by omega
  rw [e1] at h1 h2
  refine ⟨p, Finset.mem_Ioo.mpr ⟨?_, h2⟩, hp⟩
  rw [mul_comm]
  exact h1
