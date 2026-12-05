import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-! Proof of the prime-count bound and large forced-prime witness in the `0 mod 4` branch. -/

namespace ProofR1H2R2H3R3H3

open OMA.R_Erdos1052_erdos_1052_R1

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 := by
  intro n hn hq8 hsub hne
  refine ⟨card_primeFactors_le hn, ?_⟩
  obtain ⟨q, hq⟩ := hne
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
  have hqerase : q ∈ n.primeFactors.erase 2 := hsub hq
  have hqmod : q % 8 = 1 := hq8 q hqpr hqdvd
  have hqge : 17 ≤ q := by
    by_contra hlt
    have hq2 : 2 ≤ q := hqpr.two_le
    have hq9 : q = 9 := by omega
    subst hq9
    exact (by norm_num : ¬ Nat.Prime 9) hqpr
  exact ⟨q, hqerase, hqge, hqdvd⟩

end ProofR1H2R2H3R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H3 :=
  ProofR1H2R2H3R3H3.h3
