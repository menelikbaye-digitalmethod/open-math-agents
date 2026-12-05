import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Sqrt

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H2.R1
-- Credit: @ArtSabintsev
-- H1 := ∀ N p : ℕ, N < p ^ 2 ↔ Nat.sqrt N < p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro N p
  exact (Nat.sqrt_lt' (m := N) (n := p)).symm

