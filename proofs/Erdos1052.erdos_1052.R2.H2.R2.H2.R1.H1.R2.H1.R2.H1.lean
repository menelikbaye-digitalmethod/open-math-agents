import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R2.H1 := by
  have hpow5 : ∀ m : ℕ, 2 ^ (4 * m) % 5 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add, Nat.mul_mod, ih] <;> decide
  constructor
  · intro q a hq hq3 h4a hdvd
    have hnot5 : ¬ 5 ∣ 2 ^ a + 1 := by
      intro h5
      rcases h4a with ⟨m, hm⟩
      have hmod := hpow5 m
      rw [← hm] at hmod
      have := Nat.mod_eq_zero_of_dvd h5
      omega
    have ha0 : a ≠ 0 := by
      intro h
      rw [h] at hdvd
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    haveI : Fact q.Prime := ⟨hq⟩
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
      have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h'
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    have h2a_add : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hdvd
    have h2a : (2 : ZMod q) ^ a = -1 := by
      push_cast at h2a_add
      exact eq_neg_of_add_eq_zero_left h2a_add
    have hneg1_ne_1 : (-1 : ZMod q) ≠ 1 := by
      intro h
      apply h2ne
      calc
        (2 : ZMod q) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := by ring
    have h2a_ne_1 : (2 : ZMod q) ^ a ≠ 1 := by
      rw [h2a]
      exact hneg1_ne_1
    have h2_2a : (2 : ZMod q) ^ (2 * a) = 1 := by
      rw [mul_comm, pow_mul, h2a]
      norm_num
    set d := orderOf (2 : ZMod q)
    have hdvd2a : d ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr h2_2a
    have hndvda : ¬ d ∣ a := fun h => h2a_ne_1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have h2a_ne0 : 2 * a ≠ 0 := by omega
    have hd0 : d ≠ 0 := by
      intro h
      rw [h, zero_dvd_iff] at hdvd2a
      exact h2a_ne0 hdvd2a
    set v := a.factorization 2 with hv_def
    have hv_ge2 : 2 ≤ v := by
      have h4' : 2 ^ 2 ∣ a := by simpa [show (2 : ℕ) ^ 2 = 4 by rfl] using h4a
      exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp h4'
    have hv_dvd : 2 ^ v ∣ a :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr le_rfl
    have hpow_dvd_d : 2 ^ (v + 1) ∣ d := by
      by_contra hnot
      have hlt : ¬ v + 1 ≤ d.factorization 2 := fun h =>
        hnot ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr h)
      set k := d.factorization 2 with hk_def
      have hkv : k ≤ v := by omega
      have hk_dvd : 2 ^ k ∣ d :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr le_rfl
      rcases hv_dvd with ⟨m, ha_eq⟩
      rcases hk_dvd with ⟨d', hd_eq⟩
      have hd'_odd : ¬ 2 ∣ d' := by
        intro h2d'
        rcases h2d' with ⟨t, rfl⟩
        have hpow_d : 2 ^ (k + 1) ∣ d := ⟨t, by rw [hd_eq, pow_succ]; ring⟩
        have := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mp hpow_d
        omega
      have hd'_dvd : d' ∣ 2 ^ (v + 1) * m := by
        have h1 : d' ∣ d := ⟨2 ^ k, by rw [hd_eq]; ring⟩
        have h2 : d' ∣ 2 * a := dvd_trans h1 hdvd2a
        rwa [ha_eq, show 2 * (2 ^ v * m) = 2 ^ (v + 1) * m by rw [pow_succ]; ring] at h2
      have hcop : Nat.Coprime d' (2 ^ (v + 1)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hd'_odd).symm.pow_right (v + 1)
      have hd'_dvd_m : d' ∣ m := hcop.dvd_of_dvd_mul_left hd'_dvd
      have hd_dvd_a : d ∣ a := by
        rw [hd_eq, ha_eq]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 hkv) hd'_dvd_m
      exact hndvda hd_dvd_a
    have h8_d : 8 ∣ d := by
      have h8_le : 2 ^ 3 ∣ 2 ^ (v + 1) := Nat.pow_dvd_pow 2 (by omega)
      have h8_d' : 2 ^ 3 ∣ d := dvd_trans h8_le hpow_dvd_d
      rwa [show (2 : ℕ) ^ 3 = 8 by rfl] at h8_d'
    have hd_dvd_q1 : d ∣ q - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h2ne)
    have h8_q1 : 8 ∣ q - 1 := dvd_trans h8_d hd_dvd_q1
    have hq8 : q % 8 = 1 := by
      have := Nat.mod_eq_zero_of_dvd h8_q1
      omega
    exact ⟨hq8, h8_d, hnot5⟩
  · intro a ha
    have hmod : 2 ^ a % 5 = 4 := by
      rw [show a = 4 * (a / 4) + 2 by omega, pow_add, Nat.mul_mod, hpow5 (a / 4)] <;> decide
    exact Nat.dvd_of_mod_eq_zero (by omega)
