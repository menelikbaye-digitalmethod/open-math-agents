import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H2 := by
  intro N _ _ B c h
  apply (card_le_card c).trans
  simpa using card_biUnion_le_card_mul univ B (Erdos142.r 3 N)
    (fun i _ => OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard (h i).1 (h i).2)
