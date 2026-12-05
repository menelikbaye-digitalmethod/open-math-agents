import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2_H3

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

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2.H3
  intro h1 h2 h3 s1 t e1 e2
  linear_combination e1 - e2

end ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2.H3 := ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3_H3_R2_H3.leaf
