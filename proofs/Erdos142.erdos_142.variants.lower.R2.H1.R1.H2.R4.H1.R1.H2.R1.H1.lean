import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R4.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R4.H1.R1.H2.R1
-- Credit: @josusanmartin
-- The average of (F - b) times G equals the average of F times G minus b times the average of G, by linearity of the average.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  have h : Finset.expect Finset.univ (fun i => (F i - b) * G i)
      = Finset.expect Finset.univ (fun i => F i * G i) - b * Finset.expect Finset.univ G := by
    simp only [sub_mul]
    rw [Finset.expect_sub_distrib, Finset.mul_expect]
  rw [h]
  constructor <;> intro h' <;> linarith
