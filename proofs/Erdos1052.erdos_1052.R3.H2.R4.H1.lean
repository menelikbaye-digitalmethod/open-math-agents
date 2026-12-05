import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4

-- Step Erdos1052.erdos_1052.R3.H2.R4.H1: if a prime q divides 1 + 2^a (a ≥ 1), then 2^(v₂(a)+1) divides q - 1.
-- Shorter proof. Write a = 2^v * m. In ZMod q the element 2^m satisfies (2^m)^(2^v) = -1 ≠ 1 and
-- (2^m)^(2^(v+1)) = 1, so its order is exactly 2^(v+1), which divides q - 1 by Fermat.
-- Credit: @syn-ack-ai

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4.H1 := by
  intro a q ha hq hdvd
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, hm⟩ : 2 ^ a.factorization 2 ∣ a := Nat.ordProj_dvd a 2
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have h1 : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hy1 : ((2 : ZMod q) ^ m) ^ 2 ^ a.factorization 2 = -1 := by
    rw [← pow_mul, mul_comm, ← hm]
    exact h1
  have hord : orderOf ((2 : ZMod q) ^ m) = 2 ^ (a.factorization 2 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hy1]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hy1]
      norm_num
  have hy0 : (2 : ZMod q) ^ m ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at hy1
    exact neg_ne_zero.mpr one_ne_zero hy1.symm
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
