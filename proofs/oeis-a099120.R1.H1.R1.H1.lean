import OMAReductions.R_oeis_a099120_R1_H1_R1

lemma a099120_gain {n m : ℕ} (hn : n ≠ 0) (hm : 1 ≤ m) (h1 : n ∣ m.factorial)
    (h2 : ¬ n ∣ (m - 1).factorial) :
    ∃ p, p.Prime ∧ p ∣ m ∧ (m - 1).factorial.factorization p < n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hn (Nat.factorial_ne_zero _)] at h2
  simp only [Finsupp.le_def, not_forall, not_le] at h2
  obtain ⟨p, hp⟩ := h2
  have hpr : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hp
    omega
  have hfac : m.factorial = m * (m - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have h3 := Finsupp.le_def.1 ((Nat.factorization_le_iff_dvd hn (Nat.factorial_ne_zero _)).2 h1) p
  rw [hfac, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)] at h3
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.add_apply] at h3
  exact ⟨p, hpr, Nat.dvd_of_factorization_pos (by omega), hp⟩

theorem OMA.solution : OMA.R_oeis_a099120_R1_H1_R1.H1 := by
  intro k hk he hkp hk1p heq
  have hk2 : 2 ≤ k := by
    obtain ⟨r, hr⟩ := he
    omega
  obtain ⟨hm1, hkm⟩ := OMA.R_oeis_a099120_R1.kempner_spec hk
  obtain ⟨-, hk1m⟩ := OMA.R_oeis_a099120_R1.kempner_spec (show 1 ≤ k + 1 by omega)
  rw [← heq] at hk1m
  have hm2 : 2 ≤ OMA.S_oeis_a099120.kempner k := by
    by_contra h
    have h1 : OMA.S_oeis_a099120.kempner k = 1 := by omega
    rw [h1, Nat.factorial_one] at hkm
    have := Nat.le_of_dvd one_pos hkm
    omega
  have hnk : ¬ k ∣ (OMA.S_oeis_a099120.kempner k - 1).factorial := by
    intro h
    have := OMA.R_oeis_a099120_R1.kempner_le
      (show 1 ≤ OMA.S_oeis_a099120.kempner k - 1 by omega) h
    omega
  have hnk1 : ¬ (k + 1) ∣ (OMA.S_oeis_a099120.kempner k - 1).factorial := by
    intro h
    have := OMA.R_oeis_a099120_R1.kempner_le
      (show 1 ≤ OMA.S_oeis_a099120.kempner k - 1 by omega) h
    omega
  have hle : OMA.S_oeis_a099120.kempner k ≤ k := OMA.R_oeis_a099120_R1.kempner_le_self hk
  obtain ⟨m, hmdef⟩ : ∃ m, m = OMA.S_oeis_a099120.kempner k := ⟨_, rfl⟩
  rw [← hmdef] at hm2 hkm hk1m hnk hnk1 hle ⊢
  obtain ⟨p, hp, hpm, hpv⟩ := a099120_gain (n := k) (by omega) (by omega) hkm hnk
  obtain ⟨q, hq, hqm, hqv⟩ := a099120_gain (n := k + 1) (by omega) (by omega) hk1m hnk1
  have hpk : p ∣ k := Nat.dvd_of_factorization_pos (by omega)
  have hqk : q ∣ k + 1 := Nat.dvd_of_factorization_pos (by omega)
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpk
    have h1 : q ∣ 1 := (Nat.dvd_add_right hpk).1 hqk
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  have hpqm : p * q ∣ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpm hqm
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  obtain ⟨c, hc⟩ := id hpqm
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc
      omega
    · exact h
  have e1 : p * q * 1 ≤ p * q * c := Nat.mul_le_mul (le_refl (p * q)) hc1
  have e2 : p * 2 ≤ p * q := Nat.mul_le_mul (le_refl p) hq2
  have e3 : 2 * q ≤ p * q := Nat.mul_le_mul hp2 (le_refl q)
  have hpl : p < m := by
    rw [hc]
    linarith
  have hql : q < m := by
    rw [hc]
    linarith
  have hpd : p ∣ (m - 1).factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
  have hqd : q ∣ (m - 1).factorial := (Nat.Prime.dvd_factorial hq).2 (by omega)
  have hpv1 := (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).1 hpd
  have hqv1 := (hq.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).1 hqd
  have hpp : p ^ 2 ∣ k := (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  have hqq : q ^ 2 ∣ k + 1 := (hq.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  rw [pow_two] at hpp hqq
  have hmk : m < k := by
    rcases Nat.lt_or_ge m k with h | h
    · exact h
    · exfalso
      have hmk' : m = k := by omega
      rw [hmk'] at hqm
      have h1 : q ∣ 1 := (Nat.dvd_add_right hqm).1 hqk
      exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  exact ⟨p, q, hp, hq, hpp, hqq, hpqm, hmk⟩
