import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H2.R1
-- Credit: @LoudCiccio
-- H1 := ∀ p m : ℕ, p.Prime → m.factorization p = padicValNat p m

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  intro p m hp
  exact Nat.factorization_def m hp
