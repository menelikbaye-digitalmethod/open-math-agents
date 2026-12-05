import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2
import Mathlib.Algebra.Order.Chebyshev

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3_H3_R2.H3 := by
  intro I f
  simpa [nsmul_eq_mul] using
    (sq_sum_le_card_mul_sum_sq (s := I) (f := f))
