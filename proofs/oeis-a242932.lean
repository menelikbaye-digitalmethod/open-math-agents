import OMAStatements.S_oeis_a242932

theorem OMA.solution : type_of% @OMA.S_oeis_a242932.main := by
  rintro m hm ⟨-, k, hk, ⟨p, h⟩, hp⟩
  rw [h, Nat.mul_div_cancel_left _ (by omega)] at hp
  have := hp.two_le
  obtain _ | m := m
  · nlinarith
  have h1 : p < 4 * (m + 1) ^ 2 := by nlinarith
  have h2 : p < k := by nlinarith
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro (k - p) (by zify [h1.le, h2.le] at h ⊢; linear_combination h) : 4 * (m + 1) ^ 2 - p ∣ p ^ 2)
  have : 4 * (m + 1) ^ 2 = p + p ^ i := by omega
  interval_cases i
  · rcases hp.eq_one_or_self_of_dvd (2 * m + 1) ⟨2 * m + 3, by linarith⟩ with h | h <;> simp_all
    all_goals nlinarith
  · -- In the middle case, the prime must be even.
    rcases hp.eq_two_or_odd with rfl | h <;> simp_all
    all_goals omega
  · rcases le_or_gt p (2 * m + 1) with h | h <;> nlinarith
