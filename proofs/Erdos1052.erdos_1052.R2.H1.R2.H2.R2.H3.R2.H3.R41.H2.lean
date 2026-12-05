import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n := by
    have h1 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have h2 := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0
    rw [h2] at h1
    exact h1
  have hdvd : p + 1 ∣ 2 * n := by
    have hmem : (1 + p ^ n.factorization p) ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem _ hp
    rw [hfac, pow_one, hprod] at hmem
    rwa [add_comm] at hmem
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | hodd
  · exact hpow
  · exfalso
    obtain ⟨r, hrp, hrdvd, hrodd⟩ := hodd
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hrodd
    have hrdvdn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hrp).mp (dvd_trans hrdvd hdvd) with h | h
      · exfalso
        rcases Nat.prime_two.eq_one_or_self_of_dvd r h with h1 | h1
        · exact hrp.ne_one h1
        · exact hr2 h1
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvdn, hn0⟩
    have hple : p ≤ r := hmin r hrmem hr2
    obtain ⟨k, hk⟩ := hrdvd
    have hpodd : Odd p := hprime.odd_of_ne_two hp2
    have hkge : 2 ≤ k := by
      have hev : Even (r * k) := hk ▸ hpodd.add_one
      have hkeven : Even k := by
        rcases Nat.even_mul.mp hev with h | h
        · exact absurd h (Nat.not_even_iff_odd.mpr hrodd)
        · exact h
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hk
      obtain ⟨t, ht⟩ := hkeven
      omega
    have h2r : 2 * r ≤ p + 1 := by
      calc 2 * r = r * 2 := by ring
        _ ≤ r * k := Nat.mul_le_mul_left r hkge
        _ = p + 1 := hk.symm
    have hpge : 2 ≤ p := hprime.two_le
    omega
