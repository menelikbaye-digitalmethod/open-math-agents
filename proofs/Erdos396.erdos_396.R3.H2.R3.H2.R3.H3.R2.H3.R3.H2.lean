import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdiv
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hlog : L ≤ Nat.log p (2 * n) := by
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hpow : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      exact Nat.le_log_of_pow_le hp.one_lt (le_trans hpow (by omega))
  have hltlog : Nat.log p (2 * n) < 2 * n := Nat.log_lt_self p (by omega)
  have hsub : Icc 1 L ⊆ Ico 1 (2 * n + 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjL : j ≤ L := (mem_Icc.mp hj).2
    exact mem_Ico.mpr ⟨hj1, by omega⟩
  have hone : ∀ j ∈ Icc 1 L, 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjL : j ≤ L := (mem_Icc.mp hj).2
    have hdvd : p ^ j ∣ n + 1 := Nat.dvd_trans (Nat.pow_dvd_pow p hjL) hdiv
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    set m := p ^ j
    have hm : 0 < m := Nat.pow_pos hp.pos
    set a := n / m
    have hmod : n % m = m - 1 := by
      set q := (n + 1) / m
      have hq : 1 ≤ q := by
        rw [Nat.le_div_iff_mul_le hm]
        simpa [Nat.one_mul] using hle
      have hn1 : n + 1 = m * q := (Nat.mul_div_cancel' hdvd).symm
      have hsplit : n = m * (q - 1) + (m - 1) := by
        have hmul : m * q = m * (q - 1) + m := by
          calc
            m * q = m * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq]
            _ = m * (q - 1) + m * 1 := Nat.mul_add _ _ _
            _ = m * (q - 1) + m := by rw [Nat.mul_one]
        have hsum : n + 1 = m * (q - 1) + m := by rw [hn1, hmul]
        calc
          n = (n + 1) - 1 := by rw [Nat.add_sub_cancel]
          _ = m * (q - 1) + m - 1 := by rw [hsum]
          _ = m * (q - 1) + (m - 1) := Nat.add_sub_assoc (Nat.one_le_pow _ _ hp.pos) _
      have hlt : m - 1 < m := by
        have : 0 < m := hm
        omega
      rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hlt
    have hn : n = m * a + (m - 1) := by
      rw [← hmod]
      exact (Nat.div_add_mod n m).symm
    have hm2 : 2 ≤ m := by
      have : p ^ 1 ≤ m := Nat.pow_le_pow_right hp.pos hj1
      exact le_trans hp2 (by simpa [Nat.pow_one] using this)
    have hrest : m - 2 < m := by omega
    have hsplit : 2 * n = (m - 2) + m * (2 * a + 1) := by
      have hr2 : 2 * (m - 1) = m + (m - 2) := by omega
      have hmul : m * (2 * a) + m = m * (2 * a + 1) := by
        conv_lhs => arg 2; rw [← Nat.mul_one m]
        rw [← Nat.mul_add]
      calc
        2 * n = 2 * (m * a + (m - 1)) := by rw [hn]
        _ = 2 * (m * a) + 2 * (m - 1) := by rw [Nat.mul_add]
        _ = m * (2 * a) + 2 * (m - 1) := by rw [Nat.mul_left_comm]
        _ = m * (2 * a) + (m + (m - 2)) := by rw [hr2]
        _ = m * (2 * a) + m + (m - 2) := by rw [Nat.add_assoc]
        _ = m * (2 * a + 1) + (m - 2) := by rw [hmul]
        _ = (m - 2) + m * (2 * a + 1) := Nat.add_comm _ _
    have hq : (2 * n) / m = 2 * a + 1 := by
      rw [hsplit, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hrest, Nat.zero_add]
    rw [hq]
    omega
  have hnn : ∀ j ∈ Ico 1 (2 * n + 1), j ∉ Icc 1 L →
      0 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := fun _ _ _ => Nat.zero_le _
  calc
    L = ∑ j ∈ Icc 1 L, 1 := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Icc]
      omega
    _ ≤ ∑ j ∈ Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum fun j hj => hone j hj
    _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
