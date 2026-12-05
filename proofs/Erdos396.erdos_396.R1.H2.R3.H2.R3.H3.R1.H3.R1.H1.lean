import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1

/- n ≡ -1 (mod p^(k+1)) gives v_p(n-i) = v_p(i+1) for i ≤ k, so the sum is v_p((k+1)!) ≤ k. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1.H1 := by
  intro p k n hp hk hd
  have := Fact.mk hp
  have key : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hm : n - i ≠ 0 := by omega
    have hj : i + 1 ≠ 0 := by omega
    have hvk : padicValNat p (i + 1) + 1 ≤ k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h3 : p ^ padicValNat p (i + 1) < p ^ (k + 1) := lt_of_le_of_lt h1
        (lt_of_le_of_lt (show i + 1 ≤ k + 1 by omega) (Nat.lt_pow_self hp.one_lt))
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h3
      omega
    have hsum : n - i + (i + 1) = n + 1 := by omega
    have hA : p ^ padicValNat p (i + 1) ∣ n - i := by
      have h1 : p ^ padicValNat p (i + 1) ∣ n - i + (i + 1) :=
        hsum ▸ (pow_dvd_pow p (by omega)).trans hd
      exact (Nat.dvd_add_left pow_padicValNat_dvd).mp h1
    have hB : ¬ p ^ (padicValNat p (i + 1) + 1) ∣ n - i := by
      intro h
      have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i + (i + 1) :=
        hsum ▸ (pow_dvd_pow p hvk).trans hd
      exact pow_succ_padicValNat_not_dvd hj ((Nat.dvd_add_right h).mp h1)
    rw [padicValNat_dvd_iff_le hm] at hA hB
    omega
  have hfact : ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]
  rw [Finset.sum_congr rfl key, hfact]
  have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) (n := k + 1) (by omega)
  have h2 : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
    Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega)
  omega
