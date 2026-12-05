import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H2

Every prime dividing `2 ^ a + 1 ∣ n / 2 ^ a ∣ n` is odd and lies in `n.primeFactors.erase 2`.

Credit: @DPS0340
-/

namespace ProofR2H1R3H1R3H3R1H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 := by
  intro n hn ha3 hseed
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2pow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hdvd_n : 2 ^ n.factorization 2 + 1 ∣ n := hseed.trans (Nat.div_dvd_of_dvd h2pow)
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  have hsub : (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hqdvd
      omega
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqdvd.trans hdvd_n, hn0⟩⟩
  exact ⟨hsub, hodd, Nat.factorization_def n Nat.prime_two⟩

end ProofR2H1R3H1R3H3R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 :=
  ProofR2H1R3H1R3H3R1H2.h2
