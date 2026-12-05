import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1.H2

Every prime dividing `2 ^ a + 1 ∣ n / 2 ^ a ∣ n` is odd and lies in `n.primeFactors.erase 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R1H4R1H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro n hn ha1 hseed
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by rw [← haeq]; exact Nat.ordProj_dvd n 2
  have hdvd_n : 2 ^ padicValNat 2 n + 1 ∣ n := hseed.trans (Nat.div_dvd_of_dvd h2pow)
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := hqdvd
      omega
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqdvd.trans hdvd_n, hn0⟩⟩
  have h3ge : 3 ≤ 2 ^ padicValNat 2 n + 1 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha1
    norm_num at this
    omega
  exact ⟨hsub, h3ge⟩

end ProofR1H2R2H1R1H4R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H2 :=
  ProofR1H2R2H1R1H4R1H2.h2
