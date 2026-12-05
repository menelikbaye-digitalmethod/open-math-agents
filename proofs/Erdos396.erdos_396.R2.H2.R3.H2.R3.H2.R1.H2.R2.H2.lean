import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2.H2 := by
  intro p n hp hds
  haveI := Fact.mk hp
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [show n + n = 2 * n by ring] at hk
  have hv : padicValNat p (Nat.choose (2 * n) n) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact dvd_of_one_le_padicValNat (by omega)
