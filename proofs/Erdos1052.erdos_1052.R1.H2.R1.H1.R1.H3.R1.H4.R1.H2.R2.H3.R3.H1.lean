import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3

/-!
# The exact power of two dividing `n`

`2 ^ padicValNat 2 n` divides `n` (it is the largest power of two dividing it) and is
therefore at most `n` when `n > 0`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3.H1 := by
  intro n hn
  have hdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  exact ⟨hdvd, Nat.le_of_dvd hn hdvd⟩
