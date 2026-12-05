import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3

-- Shorter proof (the first solve keeps its credit).
-- p | p^k | 1 + q^r, so q^r = -1 mod p; with r = 2^v m, y = q^m has orderOf y = 2^(v+1) | p - 1; Fermat reduces r mod p - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro p k q r hp h2 hk h
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨hp.two_le.lt_of_ne' h2⟩
  have hq := (ZMod.natCast_eq_zero_iff _ p).2 ((dvd_pow_self p (by omega)).trans h)
  push_cast at hq
  have hx : (q : ZMod p) ^ r = -1 := by linear_combination hq
  have hr : r ≠ 0 := by rintro rfl; exact ZMod.neg_one_ne_one (by simpa using hx.symm)
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := r)
  have hy : ((q : ZMod p) ^ m) ^ 2 ^ padicValNat 2 r = -1 := by rw [← pow_mul, mul_comm, ← hm, hx]
  refine ⟨Nat.pos_of_ne_zero hr, orderOf_eq_prime_pow (by rw [hy]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hy]; simp) ▸ ZMod.orderOf_dvd_card_sub_one fun h => by simp [h] at hy, (ZMod.natCast_eq_zero_iff _ p).1 ?_⟩
  rw [← Nat.mod_add_div r (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one fun h => by simp [h, hr] at hx] at hq
  push_cast
  linear_combination hq
