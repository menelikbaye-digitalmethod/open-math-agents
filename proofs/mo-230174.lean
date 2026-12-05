import OMAStatements.S_mo_230174

-- Credit: @Stackcalw (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open ArithmeticFunction Finset
theorem OMA.c (x P q k y : ℕ) (hP : 1 < P) (hx : P < x) (h1 : y + P = x * (P + 1))
    (h2 : q + 1 = x * k) (h3 : q ∣ y) : False := by
  obtain ⟨c, rfl⟩ := h3
  have E : c + x * (P + 1) = P + x * (k * c) := by nlinarith
  obtain u | u | u := lt_trichotomy (k * c) (P + 1)
  · nlinarith [Nat.mul_le_mul_left x (Nat.le_of_lt_succ u)]
  · rw [u] at E
    rcases k with _ | _ | k <;> nlinarith
  · nlinarith [Nat.mul_le_mul_left x u, Nat.le_of_dvd q.succ_pos ⟨k, h2⟩]
theorem OMA.solution : type_of% @OMA.S_mo_230174.main := by
  rintro _ q n - - s hq rfl hc h
  have hn : n ≠ 0 := by rintro rfl; simp at h
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2), sigma_one_apply q,
    hq.sum_divisors] at s
  have d : q ∣ sigma 1 (n ^ 2) :=
    Nat.Coprime.dvd_of_dvd_mul_left (by simp) ⟨2 * n ^ 2, s.trans (by ring)⟩
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hn),
    Prime.dvd_finsuppProd_iff hq.prime] at d
  obtain ⟨p, hp, d⟩ := d
  simp [Nat.factorization_pow] at d hp
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_ordCompl hp.1 hn).pow_left _), sigma_one_apply_prime_pow hp.1] at h
  rw [sigma_one_apply_prime_pow hp.1] at d
  have a := hp.1.factorization_pos_of_dvd hn hp.2.1
  exact OMA.c _ _ q _ _ (Nat.one_lt_pow a.ne' hp.1.one_lt)
    (by simp [sum_range_succ, sum_pos_iff, hp.1.pos]; exact ⟨0, a⟩)
    (by simp [two_mul, add_assoc, sum_range_add, pow_add, ← mul_sum, sum_range_succ]; ring) h d
