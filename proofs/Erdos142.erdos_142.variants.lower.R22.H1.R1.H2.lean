import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1.H2 :=
  fun c η hc hη => exp_neg_mul_rpow_isLittleO_exp_neg (b := c) (p := 1 + η) hc (lt_add_of_pos_right 1 hη)
