import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H2.R3.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro n B hn hparts
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ≤ ∏ _p ∈ n.primeFactors, B :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hparts p hp)
    _ = B ^ n.primeFactors.card := by simp
