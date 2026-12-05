import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R2.H2.R1.H1
-- Original proof: @weed1231
-- Shorter proof: @Zejzz

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro n _
  have h : (n / 2 ^ padicValNat 2 n).primeFactors = n.primeFactors.erase 2 := by
    rw [← Nat.factorization_def n Nat.prime_two]
    change (ordCompl[2] n).primeFactors = _
    rw [← Nat.support_factorization, Nat.factorization_ordCompl,
      Finsupp.support_erase, Nat.support_factorization]
  rw [h]
  have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega
