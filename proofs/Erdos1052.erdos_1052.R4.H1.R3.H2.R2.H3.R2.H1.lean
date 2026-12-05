import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2
import Mathlib.NumberTheory.Multiplicity

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2.H1 := by
  intro p e hp he
  have hdiv : 3 ∣ 1 + p := by omega
  simp only [Nat.factorization_def _ Nat.prime_three]
  simpa only [one_pow] using
    (padicValNat.pow_add_pow (by decide : Odd 3) hdiv (by decide : ¬ 3 ∣ 1) he)
