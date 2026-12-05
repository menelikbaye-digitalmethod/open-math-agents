import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  have hlin : (univ.expect fun i => (F i - b) * G i) =
      (univ.expect fun i => F i * G i) - b * univ.expect fun i => G i := by
    simp_rw [sub_mul]
    rw [expect_sub_distrib, ← mul_expect]
  rw [hlin]
  constructor <;> intro h <;> linarith
