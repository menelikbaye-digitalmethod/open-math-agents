import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H1 := by
  intro n hn
  have hfac : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  refine ⟨?_, hfac⟩
  rw [hfac]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp hn)).mpr le_rfl
