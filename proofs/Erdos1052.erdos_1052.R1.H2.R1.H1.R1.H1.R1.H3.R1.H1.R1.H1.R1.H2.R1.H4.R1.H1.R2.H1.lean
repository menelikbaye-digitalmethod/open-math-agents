import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R2
-- Credit: @idyllize
-- 3 has order 2^(s+1) mod q, so 2^(s+1) | q-1 = 8(3^e-1); LTE gives 2^(s-4) | e, hence 3^(32e) = 1
-- and q | 8^32 - 7^32, impossible since q >= 8*3^256 - 7.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H1 := by
  intro s q e hs hq hq3 hdvd hqe
  have := Fact.mk hq
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at hqe
    omega
  have h3 : (3 : ZMod q) ^ (2 ^ s) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h
    linear_combination h
  have hord : orderOf (3 : ZMod q) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow
    · rw [h3]
      intro h
      have h2 : ((2 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination -h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd two_pos h2
      omega
    · rw [pow_succ, pow_mul, h3]
      norm_num
  have h30 : (3 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at h3
    exact one_ne_zero (neg_eq_zero.mp h3.symm)
  have hq1 : 2 ^ (s + 1) ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h30
  have hX : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by norm_num)
  have hq8 : q - 1 = 8 * (3 ^ e - 1) := by omega
  have h2 : 2 ^ (s - 2) ∣ 3 ^ e - 1 := by
    have hsplit : 2 ^ (s + 1) = 8 * 2 ^ (s - 2) := by
      rw [show s + 1 = 3 + (s - 2) by omega, pow_add]
      norm_num
    rw [hq8, hsplit] at hq1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hq1
  have hev : Even e := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, rfl⟩ := hodd
    have h4 : 4 ∣ 3 ^ (2 * k + 1) - 1 := by
      refine dvd_trans ?_ h2
      rw [show s - 2 = 2 + (s - 4) by omega, pow_add]
      exact Dvd.intro _ rfl
    have hm : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hX' := Nat.one_le_pow (2 * k + 1) 3 (by norm_num)
    generalize 3 ^ (2 * k + 1) = X at h4 hm hX'
    omega
  have hv : 2 ^ (s - 4) ∣ e := by
    have hlte := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) he0 hev
    rw [one_pow] at hlte
    have hne : 3 ^ e - 1 ≠ 0 := by
      have : 3 ≤ 3 ^ e := Nat.le_self_pow he0 3
      omega
    have hle : s - 2 ≤ padicValNat 2 (3 ^ e - 1) := (padicValNat_dvd_iff_le hne).mp h2
    have h4 : padicValNat 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
    have h2' : padicValNat 2 (3 - 1) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 by norm_num, padicValNat.self (by norm_num)]
    rw [h4, h2'] at hlte
    exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) pow_padicValNat_dvd
  have h32 : (3 : ZMod q) ^ (e * 32) = 1 := by
    obtain ⟨m, hm⟩ := hv
    rw [hm, show 2 ^ (s - 4) * m * 32 = 2 ^ (s + 1) * m by
      rw [show s + 1 = (s - 4) + 5 by omega, pow_add]
      ring, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
  have h7 : (7 : ZMod q) = 8 * 3 ^ e := by
    have h := congrArg (Nat.cast : ℕ → ZMod q) hqe
    push_cast at h
    rw [ZMod.natCast_self] at h
    linear_combination h
  have hdiv : q ∣ 8 ^ 32 - 7 ^ 32 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by norm_num)]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [h7, mul_pow, ← pow_mul, h32]
    ring
  have he256 : 256 ≤ e := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hv
    have h8 : 2 ^ 8 ≤ 2 ^ (s - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbig : 3 ^ 256 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he256
  have hnum : 8 ^ 32 - 7 ^ 32 + 7 < 8 * 3 ^ 256 := by norm_num
  have := Nat.le_of_dvd (by norm_num) hdiv
  omega
