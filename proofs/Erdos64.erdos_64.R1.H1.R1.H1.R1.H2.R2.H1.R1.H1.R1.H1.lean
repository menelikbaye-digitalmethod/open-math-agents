import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1

/-! Simplifies the commuting-branch argument in the same proof path at upstream
commit 88099602aee9fbd2eed9ca2eec04a7dc25e32275. -/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro X _ _ p q hc _ hd _ _
  have he (x) : p (q x) = q (p x) := Equiv.congr_fun hc.eq x
  simp [he] at hd
