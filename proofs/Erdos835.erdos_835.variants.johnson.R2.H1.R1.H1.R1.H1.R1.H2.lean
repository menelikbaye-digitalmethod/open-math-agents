import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.H1.R1
-- Credit: @dito94
-- H2 := ∀ k : ℕ, 2 ^ k ≤ (2 * k + 1).choose k
-- The reduction already proves this binomial bound as label_exists (same pattern as the
-- merged sibling step Erdos835.erdos_835.variants.johnson.R2.H1.R1.H1.R1.H2).

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1_H1_R1.label_exists
