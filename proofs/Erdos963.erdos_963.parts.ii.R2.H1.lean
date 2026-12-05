import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos963_erdos_963_parts_ii_R2.H1
  intro h n hn
  apply Erdos963.le_f
  intro A hA
  apply h (Nat.log 2 n) A
  rw [hA]
  exact Nat.pow_log_le_self 2 (by omega)
