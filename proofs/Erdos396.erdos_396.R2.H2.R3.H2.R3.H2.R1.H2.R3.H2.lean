import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R3.H2 := by
  intro p n hp hcarry
  obtain ⟨j, hj1, hj⟩ := hcarry
  haveI := Fact.mk hp
  have hmodle : n % p ^ j ≤ n := Nat.mod_le _ _
  have hjle : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hv : 1 ≤ padicValNat p (Nat.choose (2 * n) n) := by
    rw [padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one (Nat.log p (2 * n)))]
    simp only [show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact dvd_of_one_le_padicValNat hv
