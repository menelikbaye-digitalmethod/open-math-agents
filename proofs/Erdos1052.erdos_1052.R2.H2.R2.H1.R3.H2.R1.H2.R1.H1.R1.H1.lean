import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1




namespace ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1
  intro k p hk hp hp13
  dsimp only
  intro h5 hpL
  have hk1 : k = 1 ∨ 2 ≤ k := by omega
  rcases hk1 with rfl | hk2
  · norm_num at hpL
    first
      | omega
      | (have := Nat.le_of_dvd (by norm_num) hpL; omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ m := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * (m + 2) + 1) = 32 * (t * t) := by rw [ht]; ring
  have e2 : 2 ^ (m + 2 + 1) = 8 * t := by rw [ht]; ring
  have e3 : 2 ^ (m + 4) = 16 * t := by rw [ht]; ring
  rw [e1, e2] at h5 hpL ⊢
  have ht1 : 1 ≤ t := by rw [ht]; exact Nat.one_le_two_pow
  have hst : t ≤ t * t := Nat.le_mul_of_pos_left t ht1
  have h15 : t % 15 = 2 ^ (m % 4) := by
    rw [ht]
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
    rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
      rw [h] <;> norm_num
  have hs15 : (t * t) % 15 = (t % 15) * (t % 15) % 15 := Nat.mul_mod _ _ _
  have hm0 : 1 ≤ m ∨ (t = 1 ∧ t * t = 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · right; rw [ht, h]; norm_num
    · left; exact h
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize hS : t * t = s at *
  have hLpos : 0 < (32 * s + 1 - 8 * t) / 5 := by omega
  have hpl := Nat.le_of_dvd hLpos hpL
  have hodd : Odd (32 * s + 1 - 8 * t) := ⟨16 * s - 4 * t, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
      rw [h] at h15 <;> norm_num at h15 <;> rw [h15] at hs15 <;> norm_num at hs15 <;>
      omega
  · have hM : 32 * s + 1 + 8 * t = 16 * t + (32 * s + 1 - 8 * t) := by omega
    rw [hM, Nat.coprime_add_self_right, ← e3]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  · rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
      rw [h] at h15 <;> norm_num at h15 <;> rw [h15] at hs15 <;> norm_num at hs15 <;>
      omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1_H1.leaf
