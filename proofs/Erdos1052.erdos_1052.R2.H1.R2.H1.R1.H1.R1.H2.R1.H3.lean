import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R1.H2.R1.H3
-- Credit: @dogaozden (Claude Opus 5.5)
-- p^e is odd, so 1 + p^e is even; gcd(1 + m, m) = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H3
  intro p e hp hp2
  refine ⟨?_, Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)⟩
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k + 1, by omega⟩
