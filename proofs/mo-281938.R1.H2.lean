import OMAReductions.R_mo_281938_R1

-- Step H2 of reduction mo-281938.R1 (reductions/mo-281938.R1.lean)
-- Credit: @julianibarz

open OMA.S_mo_281938 Finset

theorem OMA.solution : OMA.R_mo_281938_R1.H2 := by
  intro n ⟨hn1, ε, hε, hmax⟩
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hn0 : n ≠ 0 := by omega
  let e := n.factorization p
  let y := n / p ^ e
  have hdvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hny : p ^ e * y = n := Nat.mul_div_cancel' hdvd
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hny; exact hn0 hny.symm
  have hndvd : ¬ p ∣ y := Nat.not_dvd_ordCompl hp hn0
  have hcop_pe : Nat.Coprime (p ^ e) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hcop_pe1 : Nat.Coprime (p ^ (e + 1)) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e + 1)
  have hdn : n.divisors.card = (e + 1) * y.divisors.card := by
    rw [← hny, hcop_pe.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  have hdy_pos : (0 : ℝ) < (y.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr (Nat.nonempty_divisors.mpr hy0)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpε_gt1 : (1 : ℝ) < (p : ℝ) ^ ε := Real.one_lt_rpow hp1 hε
  have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := by linarith
  have hpε_sub : 0 < (p : ℝ) ^ ε - 1 := sub_pos.mpr hpε_gt1
  have hnε_pos : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
  -- Upper bound: 1 / (p^ε - 1) < e + 1 from strict comparison with p * n > n
  have hupper : 1 / ((p : ℝ) ^ ε - 1) < (e : ℝ) + 1 := by
    have hpn_gt : n < p * n := lt_mul_of_one_lt_left (by omega) hp.one_lt
    have hpn_ge1 : 1 ≤ p * n := by omega
    have hpn_eq : p * n = p ^ (e + 1) * y := by rw [← hny, pow_succ']; ring
    have hdpn : (p * n).divisors.card = (e + 2) * y.divisors.card := by
      rw [hpn_eq, hcop_pe1.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range]
    have hlt := (hmax (p * n) hpn_ge1).2 hpn_gt
    rw [hdpn, hdn, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow hp_pos.le hn_pos.le] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt (div_pos hnε_pos hdy_pos)
    have hlhs : ((((e + 2 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (n : ℝ) ^ ε)) *
        ((n : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 2 : ℕ) : ℝ) / (p : ℝ) ^ ε := by
      field_simp [hpε_pos.ne', hnε_pos.ne', hdy_pos.ne']
    have hrhs : ((((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / (n : ℝ) ^ ε) *
        ((n : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 1 : ℕ) : ℝ) := by
      field_simp [hnε_pos.ne', hdy_pos.ne']
    have h2 : ((e + 2 : ℕ) : ℝ) / (p : ℝ) ^ ε < ((e + 1 : ℕ) : ℝ) := by linarith
    rw [div_lt_iff₀ hpε_pos] at h2
    rw [div_lt_iff₀ hpε_sub]
    push_cast at h2
    nlinarith
  -- Lower bound: e ≤ 1 / (p^ε - 1) from comparison with n / p < n (when e ≥ 1)
  have hlower : (e : ℝ) ≤ 1 / ((p : ℝ) ^ ε - 1) := by
    by_cases he0 : e = 0
    · rw [he0, Nat.cast_zero]; positivity
    · have he1 : 1 ≤ e := by omega
      have hcop_em1 : Nat.Coprime (p ^ (e - 1)) y :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e - 1)
      let n' := p ^ (e - 1) * y
      have hn'_mul : p * n' = n := by
        dsimp [n']
        rw [← hny, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      have hn'_ge1 : 1 ≤ n' := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hy0)
      have hn'_lt : n' < n := by
        rw [← hn'_mul]
        exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
      have hn'ε_pos : (0 : ℝ) < (n' : ℝ) ^ ε := Real.rpow_pos_of_pos hn'_pos ε
      have hdn' : n'.divisors.card = e * y.divisors.card := by
        dsimp [n']
        rw [hcop_em1.card_divisors_mul, Nat.divisors_prime_pow hp, card_map, card_range,
          Nat.sub_add_cancel he1]
      have hle := (hmax n' hn'_ge1).1 hn'_lt
      rw [hdn', hdn, ← hn'_mul, Nat.cast_mul e, Nat.cast_mul (e + 1), Nat.cast_mul p n',
        Real.mul_rpow hp_pos.le hn'_pos.le] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (div_pos hn'ε_pos hdy_pos).le
      have hlhs : (((e : ℝ) * (y.divisors.card : ℝ)) / (n' : ℝ) ^ ε) *
          ((n' : ℝ) ^ ε / (y.divisors.card : ℝ)) = (e : ℝ) := by
        field_simp [hn'ε_pos.ne', hdy_pos.ne']
      have hrhs : ((((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (n' : ℝ) ^ ε)) *
          ((n' : ℝ) ^ ε / (y.divisors.card : ℝ)) = ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ε := by
        field_simp [hpε_pos.ne', hn'ε_pos.ne', hdy_pos.ne']
      have h2 : (e : ℝ) ≤ ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ ε := by linarith
      rw [le_div_iff₀ hpε_pos] at h2
      rw [le_div_iff₀ hpε_sub]
      push_cast at h2
      nlinarith
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlower, hupper⟩ |>.symm
