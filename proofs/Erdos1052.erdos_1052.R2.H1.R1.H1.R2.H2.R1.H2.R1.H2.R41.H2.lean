import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41

/-! Proof that the smallest odd prime factor occurring once is Mersenne. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hdvd_prod : (1 + p ^ n.factorization p) ∣
      ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
    Finset.dvd_prod_of_mem _ hp
  rw [hfac, pow_one] at hdvd_prod
  have hdvd : p + 1 ∣ 2 * n := by
    have h1 : 1 + p = p + 1 := Nat.add_comm 1 p
    rw [h1, hsum] at hdvd_prod
    exact hdvd_prod
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with
    ⟨c, hc⟩ | ⟨r, hr_prime, hr_dvd, hr_odd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr_dvd2n : r ∣ 2 * n := hr_dvd.trans hdvd
    have hr_dvd_n : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr_prime).mp hr_dvd2n with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h1
        · have hge : 2 ≤ r := hr_prime.two_le
          omega
        · obtain ⟨m, hm⟩ := hr_odd
          omega
      · exact h
    have hr_mem : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hnpos.ne'⟩
    have hr_ne2 : r ≠ 2 := by
      intro h
      obtain ⟨m, hm⟩ := hr_odd
      omega
    have hle_min : p ≤ r := hmin r hr_mem hr_ne2
    have hr_le : r ≤ p + 1 := Nat.le_of_dvd (by have := hp_prime.pos; omega) hr_dvd
    have hr_ne_succ : r ≠ p + 1 := by
      intro h
      obtain ⟨k, hk⟩ := hp_odd
      obtain ⟨m, hm⟩ := hr_odd
      omega
    have hr_ne_p : r ≠ p := by
      intro hreq
      rw [hreq] at hr_dvd
      have h1 : p ∣ (p + 1 - p) := Nat.dvd_sub hr_dvd (dvd_refl p)
      simp at h1
      have hge : 2 ≤ p := hp_prime.two_le
      omega
    omega
