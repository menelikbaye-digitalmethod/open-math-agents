import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3.R2
-- Credit: @josusanmartin
-- With d minimal such that r ^ d is -1 mod q, the order of r mod q is exactly 2 * d, which divides q - 1, and r ^ e = -1 forces e to be an odd multiple of d.

lemma oma_dvd_iff_neg_one (q r j : ℕ) : q ∣ 1 + r ^ j ↔ (r : ZMod q) ^ j = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2.H1 := by
  classical
  intro q r e hq hq2 he
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨by have := hq.two_le; omega⟩
  have hex : ∃ j, q ∣ 1 + r ^ j := ⟨e, he⟩
  set d := Nat.find hex with hd
  have hdq : q ∣ 1 + r ^ d := Nat.find_spec hex
  have hmin : ∀ j < d, ¬ q ∣ 1 + r ^ j := fun j hj => Nat.find_min hex hj
  set x : ZMod q := (r : ZMod q) with hx
  have hxd : x ^ d = -1 := (oma_dvd_iff_neg_one q r d).mp hdq
  have hxe : x ^ e = -1 := (oma_dvd_iff_neg_one q r e).mp he
  have hne : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hxd
    exact hne hxd.symm
  have hx2d : x ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hxd]; norm_num
  have hodvd : orderOf x ∣ 2 * d := orderOf_dvd_iff_pow_eq_one.mpr hx2d
  have hopos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hodvd (by omega)
  have hoeven : Even (orderOf x) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k0, hk0⟩ := hodd
    have hcop : Nat.Coprime (orderOf x) 2 := Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by rintro ⟨c, hc⟩; omega))
    have h1 : orderOf x ∣ d := hcop.dvd_of_dvd_mul_left hodvd
    rw [orderOf_dvd_iff_pow_eq_one, hxd] at h1
    exact hne h1
  obtain ⟨m, hm⟩ := hoeven
  have hm0 : m ≠ 0 := by omega
  have hxm : x ^ m = -1 := by
    have h1 : (x ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = orderOf x by omega]
      exact pow_orderOf_eq_one x
    rcases sq_eq_one_iff.mp h1 with h | h
    · exact absurd h (pow_ne_one_of_lt_orderOf hm0 (by omega))
    · exact h
  have hdm : d ≤ m := by
    by_contra hlt
    exact hmin m (by omega) ((oma_dvd_iff_neg_one q r m).mpr hxm)
  have hmd : m ≤ d := by
    have h1 : m * 2 ∣ d * 2 := by
      have h2 := hodvd
      rw [hm] at h2
      rwa [show m + m = m * 2 by ring, mul_comm 2 d] at h2
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h1)
  have ho : orderOf x = 2 * d := by omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd0] at hxd
    exact one_ne_zero (neg_eq_zero.mp hxd.symm)
  refine ⟨d, ?_, hdq, hmin, ?_⟩
  · rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  · have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hxe]; norm_num
    have h1 : 2 * d ∣ 2 * e := by rw [← ho]; exact orderOf_dvd_iff_pow_eq_one.mpr h2e
    obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h1
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨k, hk⟩
    · exfalso
      have : x ^ e = 1 := by
        rw [ht, hs, show d * (s + s) = 2 * d * s by ring, pow_mul, hx2d, one_pow]
      exact hne (hxe.symm.trans this)
    · exact ⟨k, by rw [ht, hk]⟩
