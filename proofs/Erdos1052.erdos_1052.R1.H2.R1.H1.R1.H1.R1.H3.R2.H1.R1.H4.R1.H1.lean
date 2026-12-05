import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

/-! The prime divisor 134382593 forces the weight at 5 to be at least two. -/

open Erdos1052R2H1R1Helpers

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1.H1 := by
  intro W mult _ _ shift
  refine ⟨0, ?_⟩
  intro e a _ hmod _ _ _ _ hbound
  have hd : 134382593 ∣ 3 ^ e + 1 :=
    (by decide +kernel : 134382593 ∣ (3 : ℕ) ^ 512 + 1).trans
      (pow_add_one_dvd_of_mod (d := 512) (by decide) hmod)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have hp : Nat.Prime 134382593 := by norm_num
  have hlow : 2 ≤ W 5 (3 ^ e + 1) := calc
    2 ≤ W 5 5 + W 5 5 := Nat.add_le_add h5 h5
    _ = W 5 (5 * 5) := (mult 5 5 5 (by decide) (by decide)).symm
    _ ≤ W 5 3499 := W_step_dvd mult shift (by norm_num) (by decide) (by decide)
    _ ≤ W 5 134382593 := W_step_dvd mult shift hp (by decide) (by decide)
    _ ≤ W 5 (3 ^ e + 1) := weight_mono_dvd mult (by positivity) hd
  have hupp := hbound 5 (by norm_num) (by decide)
  omega
