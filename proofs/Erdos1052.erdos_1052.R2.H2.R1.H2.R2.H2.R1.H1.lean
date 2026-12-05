import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R1
-- Credit: @josephcsoti
-- V1 = 2. For odd a, -2 is a square modulo any prime p dividing 2^a+1, so p is 1 or 3 mod 8;
-- with p = 3 mod 4 this forces p = 3 mod 8, hence 8 does not divide 1 + p.

namespace OMAW2

theorem mod8 (p a : ℕ) (hp : p.Prime) (ha : Odd a) (hd : p ∣ 2 ^ a + 1) (h4 : p % 4 = 3) :
    p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨k, rfl⟩ := ha
  have hz : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 ^ (k + 1), ?_⟩
    have : (2 : ZMod p) ^ (k + 1) * 2 ^ (k + 1) = 2 * 2 ^ (2 * k + 1) := by ring
    rw [this]
    linear_combination (-2 : ZMod p) * hz
  rcases (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq with h | h <;> omega

theorem val_le (p : ℕ) (h8 : p % 8 = 3) : (1 + p).factorization 2 ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ (1 + p).factorization 2 := by omega
  have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3
  omega

end OMAW2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro c _ _ _ _ _
  refine ⟨2, ?_⟩
  intro a S b u _ ha _ _ hS _ _ p hp h4 hd
  exact OMAW2.val_le p (OMAW2.mod8 p a (hS p hp).1 ha hd h4)
