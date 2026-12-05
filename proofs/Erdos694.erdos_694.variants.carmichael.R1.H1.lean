import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R1

-- Credit: @Oceanswave
/-! Universal quadratic totient bound `x ≤ 2 * (Nat.totient x) ^ 2` and Carmichael `4 ∣ m`
even-preimage uniqueness bridge for `Erdos694.erdos_694.variants.carmichael.R1.H1`. -/

private lemma odd_prime_pow_le_totient_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := by
  rw [Nat.totient_prime_pow hp (by omega), mul_pow]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, pow_zero, pow_one]
    have h1 : p - 1 + 1 = p := by omega
    nlinarith
  · have hpow_le : p ^ k ≤ (p ^ (k - 1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega)
    have hpm1 : 1 ≤ (p - 1) ^ 2 := one_le_pow₀ (by omega : 1 ≤ p - 1)
    exact hpow_le.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < (p - 1) ^ 2))

private lemma odd_le_totient_sq : ∀ x : ℕ, Odd x → x ≤ (Nat.totient x) ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hodd
    by_cases hx1 : x = 1
    · subst hx1; simp
    have hx3 : 3 ≤ x := by
      rcases hodd with ⟨t, rfl⟩
      omega
    let p := x.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ x := Nat.minFac_dvd x
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        rcases hodd with ⟨t, rfl⟩
        omega
      omega
    let k := x.factorization p
    have hk1 : 1 ≤ k := by
      have hpos : 0 < x.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
      omega
    have hpk_dvd : p ^ k ∣ x := Nat.ordProj_dvd x p
    let y := x / p ^ k
    have hxy : p ^ k * y = x := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) y := by
      refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr fun hpy => ?_)
      have : p ^ (k + 1) ∣ x := by
        rw [← hxy, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ k) hpy
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
      omega
    have hy_lt : y < x := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega : 1 < p) (by omega : k ≠ 0)
      have hy_pos : 0 < y := Nat.pos_of_ne_zero fun hy0 => by
        rw [hy0, mul_zero] at hxy
        omega
      nlinarith
    have hy_odd : Odd y := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      have h2y : 2 ∣ y := even_iff_two_dvd.mp hnot
      have h2x : 2 ∣ x := hxy ▸ dvd_mul_of_dvd_right h2y (p ^ k)
      rcases hodd with ⟨t, rfl⟩
      omega
    have h1 : p ^ k ≤ (Nat.totient (p ^ k)) ^ 2 := odd_prime_pow_le_totient_sq hp hp3 hk1
    have h2 : y ≤ (Nat.totient y) ^ 2 := ih y hy_lt hy_odd
    have htot : Nat.totient x = Nat.totient (p ^ k) * Nat.totient y := by
      rw [← hxy, Nat.totient_mul hcop]
    rw [htot, mul_pow, ← hxy]
    exact Nat.mul_le_mul h1 h2

private lemma le_two_mul_totient_sq (x : ℕ) : x ≤ 2 * (Nat.totient x) ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  let k := x.factorization 2
  have h2k_dvd : 2 ^ k ∣ x := Nat.ordProj_dvd x 2
  let y := x / 2 ^ k
  have hxy : 2 ^ k * y = x := Nat.mul_div_cancel' h2k_dvd
  have hcop : Nat.Coprime (2 ^ k) y := by
    refine Nat.Coprime.pow_left k (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2y => ?_)
    have : 2 ^ (k + 1) ∣ x := by
      rw [← hxy, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ k) h2y
    have hle : k + 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp this
    omega
  have hy_odd : Odd y := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have h2y : 2 ∣ y := even_iff_two_dvd.mp hnot
    have h2_ndvd : ¬ 2 ∣ y := by
      intro hd
      have : 2 ^ (k + 1) ∣ x := by
        rw [← hxy, pow_succ]
        exact Nat.mul_dvd_mul_left (2 ^ k) hd
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp this
      omega
    exact h2_ndvd h2y
  have hy_le : y ≤ (Nat.totient y) ^ 2 := odd_le_totient_sq y hy_odd
  have htot : Nat.totient x = Nat.totient (2 ^ k) * Nat.totient y := by
    rw [← hxy, Nat.totient_mul hcop]
  rw [htot, mul_pow, ← hxy]
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, one_mul, Nat.totient_one, one_pow, one_mul]
    omega
  · have h2k_le : 2 ^ k ≤ 2 * (Nat.totient (2 ^ k)) ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
      simp only [Nat.reduceSub, mul_one, ← pow_mul]
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
    calc 2 ^ k * y ≤ (2 * (Nat.totient (2 ^ k)) ^ 2) * (Nat.totient y) ^ 2 :=
          Nat.mul_le_mul h2k_le hy_le
      _ = 2 * ((Nat.totient (2 ^ k)) ^ 2 * (Nat.totient y) ^ 2) := by ring

theorem OMA.solution : OMA.R_Erdos694_erdos_694_variants_carmichael_R1.H1 := by
  rintro ⟨m, hm4, h4m, huniq⟩
  refine ⟨Nat.totient m, Nat.totient_pos.mpr (by omega), m, rfl, fun x hx => ?_⟩
  have hx_pos : 1 ≤ x := by
    by_contra hx0
    have : x = 0 := by omega
    rw [this, Nat.totient_zero] at hx
    have : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
    omega
  have hx_bd : x ≤ 2 * (Nat.totient m) ^ 2 := by
    rw [← hx]
    exact le_two_mul_totient_sq x
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hodd
  · have hk_eq : k + k = 2 * k := by omega
    rw [hk_eq] at hx hx_pos hx_bd ⊢
    by_contra hne
    exact huniq k (by omega) (by omega) hne hx
  · have hcop2 : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2x => by
      rcases hodd with ⟨t, rfl⟩
      omega
    have htot2 : Nat.totient (2 * x) = Nat.totient m := by
      rw [Nat.totient_mul hcop2, Nat.totient_two, one_mul, hx]
    have h2x_ne : 2 * x ≠ m := by
      intro heq
      rw [← heq] at h4m
      rcases hodd with ⟨t, rfl⟩
      rcases h4m with ⟨q, hq⟩
      omega
    exact absurd htot2 (huniq x hx_pos hx_bd h2x_ne)
