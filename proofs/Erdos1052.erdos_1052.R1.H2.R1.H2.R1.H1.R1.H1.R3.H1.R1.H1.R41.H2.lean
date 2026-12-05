import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := hpp.odd_of_ne_two hp2
  have hnpos : 0 < n := hn.2
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have h1 : (1 + p ^ n.factorization p) ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem _ hp
    rw [hprod, hfac, pow_one] at h1
    rwa [add_comm] at h1
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hrodd
      omega
    have hr_not_dvd_two : ¬ r ∣ 2 := by
      intro h
      have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hge : 2 ≤ r := hrp.two_le
      exact hr2 (by omega)
    have hrdvd2n : r ∣ 2 * n := hrdvd.trans hdvd
    have hrdvdn : r ∣ n := by
      rcases (hrp.dvd_mul.mp hrdvd2n) with h | h
      · exact absurd h hr_not_dvd_two
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvdn, hnpos.ne'⟩
    have hple : p ≤ r := hmin r hrmem hr2
    have heven : Even (p + 1) := hpodd.add_one
    obtain ⟨m, hm⟩ := heven
    have hrdvdm : r ∣ m := by
      have h : r ∣ 2 * m := by
        have h2 : p + 1 = 2 * m := by omega
        rwa [h2] at hrdvd
      rcases (hrp.dvd_mul.mp h) with h | h
      · exact absurd h hr_not_dvd_two
      · exact h
    have hmpos : 0 < m := by
      have : 2 ≤ p := hpp.two_le
      omega
    have hrle : r ≤ m := Nat.le_of_dvd hmpos hrdvdm
    have : 2 ≤ p := hpp.two_le
    omega
