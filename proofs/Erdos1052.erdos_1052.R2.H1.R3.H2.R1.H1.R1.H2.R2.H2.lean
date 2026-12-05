import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_m3 (p e : ℕ) (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨h2, s, rfl⟩ := h
  have h4 : 4 ^ s % 3 = 1 := by (rw [Nat.pow_mod]) <;> norm_num
  have hm : p ^ (2 * s + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul]
    norm_num
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2
  intro p e hp hp2 hp3 ⟨s, hs⟩
  have hsq : p ^ 2 % 4 = 1 := by (rw [Nat.pow_mod, hp3]) <;> norm_num
  have h4 : p ^ e % 4 = 3 := by
    (rw [hs, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp3]) <;> norm_num
  have hd : 2 ^ 2 ∣ 1 + p ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

end ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2 := ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2_H2.leaf
