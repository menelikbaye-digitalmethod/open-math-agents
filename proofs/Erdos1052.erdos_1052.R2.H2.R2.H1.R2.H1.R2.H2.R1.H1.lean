import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R2.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1_H1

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

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H1
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)

end ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R2_H2_R1_H1.leaf
