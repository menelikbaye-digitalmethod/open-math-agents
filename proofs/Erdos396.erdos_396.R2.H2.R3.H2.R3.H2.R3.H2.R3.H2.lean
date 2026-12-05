import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3.H2 := by
  intro p n hp hcarry
  obtain ⟨j, hj1, hj⟩ := hcarry
  haveI := Fact.mk hp
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hmodle : n % p ^ j ≤ n := Nat.mod_le _ _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.zero_mod] at hj
      omega
    · exact h
  have hjle : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hv : 1 ≤ padicValNat p (Nat.choose (2 * n) n) := by
    rw [padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one (Nat.log p (2 * n)))]
    simp only [show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩⟩
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [show n + n = 2 * n by ring] at hk
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h2 : 1 * 1 ≤ (p - 1) * padicValNat p (Nat.choose (2 * n) n) := Nat.mul_le_mul hp1 hv
  omega
