import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2

-- Step H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1.R2 (reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2.H1 := by
  intro k₀ j hk hj hlt hwindow
  have hj3 : 3 ≤ j := by
    by_contra! hj3
    have hj2 : j = 2 := by omega
    subst j
    have hk4 : k₀ ≤ 4 := by
      by_contra! hk4
      have hpow : (2 : ℕ) ^ 4 ≤ 2 ^ (k₀ - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at hpow hlt
      omega
    interval_cases k₀ <;> norm_num at hwindow
  refine ⟨0, ?_⟩
  intro a S' hka ha hfac _ _ _ hS _ hbalance
  exfalso
  have ha0 : a ≠ 0 := by omega
  have h9 : 9 ∣ a :=
    (Nat.prime_three.pow_dvd_iff_le_factorization ha0).mpr (by omega : 2 ≤ a.factorization 3)
  obtain ⟨m, hm⟩ := h9
  have hmOdd : Odd m := (Nat.odd_mul.mp (hm ▸ ha)).2
  have hfactor : (2 : ℕ) ^ 9 + 1 ∣ 2 ^ a + 1 := by
    rw [hm, pow_mul]
    simpa only [one_pow] using hmOdd.nat_add_dvd_pow_add_pow (2 ^ 9) 1
  have h19 : 19 ∣ (2 : ℕ) ^ a + 1 :=
    (by norm_num : 19 ∣ (2 : ℕ) ^ 9 + 1).trans hfactor
  have hprimes : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
      (hd : p ∣ (2 ^ a + 1) * ∏ q ∈ S', (1 + q)) : p ∈ S' :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.mem_S'_of_dvd
      Nat.prime_three hprimes hbalance hp hp2 hp3 hd
  have h19mem : 19 ∈ S' :=
    hmem (by decide) (by omega) (by omega) (dvd_mul_of_dvd_left h19 _)
  have h5 : 5 ∣ ∏ p ∈ S', (1 + p) :=
    (by norm_num : 5 ∣ (1 : ℕ) + 19).trans (Finset.dvd_prod_of_mem _ h19mem)
  have h5mem : 5 ∈ S' :=
    hmem (by decide) (by omega) (by omega) (dvd_mul_of_dvd_right h5 _)
  exact (by omega : (5 : ℕ) % 3 ≠ 1) (hS 5 h5mem).2.2.2.1
