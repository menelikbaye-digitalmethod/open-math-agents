import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3.R4.H2: if 32 ∣ 1 + q then q ≡ 31 (mod 32) and
-- 2 ^ 5 ∣ 1 + q. Since q ≡ 7 (mod 8), 2 is a square mod q, so 2 ^ ((q - 1) / 2) ≡ 1 with
-- (q - 1) / 2 odd; then 2 ^ a ≡ -1 would give -1 = (2 ^ a) ^ ((q - 1) / 2) = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H2 := by
  intro q a hq h32
  have hq31 : q % 32 = 31 := by omega
  refine ⟨hq31, (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by norm_num; exact h32),
    fun hd => ?_⟩
  haveI := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  obtain ⟨y, hy⟩ : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inr (by omega))
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact h2ne hy
  have hhalf : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hy, ← pow_two, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have ha : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hmodd : Odd ((q - 1) / 2) := ⟨(q - 1) / 4, by omega⟩
  have e1 : ((2 : ZMod q) ^ a) ^ ((q - 1) / 2) = -1 := by rw [ha, hmodd.neg_one_pow]
  have e2 : ((2 : ZMod q) ^ a) ^ ((q - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hhalf, one_pow]
  rw [e1] at e2
  exact h2ne (by linear_combination -e2)
