import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3

-- Shorter proof (the first solve keeps its credit).
-- q^r = -1 mod p; with r = 2^v m, y = q^m has y^(2^v) = -1, so orderOf y = 2^(v+1), which divides p - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3.H1 := by
  intro p q r hp h2 h
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨hp.two_le.lt_of_ne' h2⟩
  have hq := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at hq
  have hx : (q : ZMod p) ^ r = -1 := by linear_combination hq
  have hr : r ≠ 0 := by rintro rfl; exact ZMod.neg_one_ne_one (by simpa using hx.symm)
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := r)
  have hy : ((q : ZMod p) ^ m) ^ 2 ^ padicValNat 2 r = -1 := by rw [← pow_mul, mul_comm, ← hm, hx]
  exact ⟨Nat.pos_of_ne_zero hr, orderOf_eq_prime_pow (by rw [hy]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hy]; simp) ▸ ZMod.orderOf_dvd_card_sub_one fun h => by simp [h] at hy⟩
