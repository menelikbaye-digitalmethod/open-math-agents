import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H1 := by
  intro k t p hp _ht hle
  have hdiv : p ∣ (k + 1).factorial := (hp.dvd_factorial).mpr hle
  have hpow : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) :=
    pow_dvd_pow_of_dvd hdiv (k + 1)
  exact dvd_mul_of_dvd_right hpow t
