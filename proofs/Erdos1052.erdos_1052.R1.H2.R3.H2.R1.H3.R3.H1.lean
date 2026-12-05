import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3
import Mathlib

/-!
`1 + p ^ e` is coprime to `p ^ e`: since `gcd (m + n) n = gcd m n`, the gcd is `gcd 1 (p ^ e) = 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
