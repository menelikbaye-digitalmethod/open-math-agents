import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R1_H3_R1.H2 := by
  intro q hq _ E hE
  have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  positivity
