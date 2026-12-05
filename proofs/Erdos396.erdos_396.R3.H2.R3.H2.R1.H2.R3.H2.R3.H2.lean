import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3.H2 := by
  intro p a n hp hdvd
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 := Nat.le_of_dvd (by norm_num) hdvd
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    · have := Nat.one_lt_pow (by omega : a ≠ 0) (by omega : 1 < p)
      omega
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : n ≤ 2 * n) (Nat.lt_add_one (Nat.log p (2 * n))),
    show 2 * n - n = n by omega]
  have hsub : Finset.Icc 1 a ⊆ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hpj2 : 2 ≤ p ^ j := le_trans hp2 (Nat.le_self_pow (by omega) p)
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hjdvd
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hm : n + 1 ≡ (p ^ j - 1) + 1 [MOD p ^ j] := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ p ^ j)]
        exact (Nat.modEq_zero_iff_dvd.mpr hjdvd).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      have h' := Nat.ModEq.add_right_cancel' 1 hm
      have h'' : n % p ^ j = (p ^ j - 1) % p ^ j := h'
      rw [h'', Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, Nat.lt_add_one_of_le (Nat.le_log_of_pow_le (by omega) (by omega))⟩, ?_⟩
    rw [hmod]
    omega
  have h := Finset.card_le_card hsub
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
