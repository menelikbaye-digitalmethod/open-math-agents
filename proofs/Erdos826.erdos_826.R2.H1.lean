import OMAReductions.R_Erdos826_erdos_826_R2
import Mathlib

open Filter Asymptotics

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R2.H1 := by
  unfold OMA.R_Erdos826_erdos_826_R2.H1
  rintro ⟨C, hC, hinf⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, hinf.mono ?_⟩
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  intro k hk
  exact_mod_cast hn k hk
