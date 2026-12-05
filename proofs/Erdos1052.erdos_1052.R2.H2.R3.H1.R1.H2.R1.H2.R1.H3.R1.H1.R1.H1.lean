import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.
--
-- Take K = 1. If the odd part of 1 + q is 1, then 1 + q = 2 ^ k. If moreover q % 8 = 3, then
-- (1 + q) % 8 = 4, so k = 2 (k ≤ 1 is too small, k ≥ 3 makes 8 divide 2 ^ k), hence q = 3.
-- So the counted set is contained in {3} and has at most one element.

namespace Erdos1052MersenneThree

theorem eq_three_of_ordCompl {q : ℕ} (hord : ordCompl[2] (1 + q) = 1) (h8 : q % 8 = 3) :
    q = 3 := by
  have heq : 2 ^ (1 + q).factorization 2 = 1 + q := by
    simpa [hord] using Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  set k := (1 + q).factorization 2
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> omega
  · have h8d : 8 ∣ 2 ^ k := by
      have hd : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk
      simpa using hd
    omega

end Erdos1052MersenneThree

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c _ _
  refine ⟨1, ?_⟩
  intro a S b u _ _ _ _ _ p _
  refine (Finset.card_le_card (t := ({3} : Finset ℕ)) ?_).trans (by simp)
  intro q hq
  obtain ⟨_, _, hord, h8⟩ := Finset.mem_filter.mp hq
  simp [Erdos1052MersenneThree.eq_three_of_ordCompl hord h8]
