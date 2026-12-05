-- retrigger check-proof once more
-- retrigger check-proof again
-- retrigger check-proof
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R3

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R3.H3 := by
  intro n ha hprod
  have hn0 : n ≠ 0 := by
    intro h
    rw [Nat.factorization_def n Nat.prime_two, h, padicValNat_zero_right] at ha
    omega
  set a := n.factorization 2
  have hproj : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have h2dvd : 2 ∣ n := Nat.dvd_trans (dvd_pow_self 2 (by omega)) hproj
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hz_dvd_prod : 1 + 2 ^ a ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hself : 2 ^ a * (n / 2 ^ a) = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hmul : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    conv_lhs => rw [← hself]
    rw [← mul_assoc, ← pow_succ']
  have hz_dvd : 1 + 2 ^ a ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    rw [← hmul, ← hprod]
    exact hz_dvd_prod
  have hodd : Odd (1 + 2 ^ a) := by
    rw [add_comm]
    exact Even.add_one (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := (Odd.coprime_two_right hodd).pow_right _
  have hdiv : 1 + 2 ^ a ∣ n / 2 ^ a := Nat.Coprime.dvd_of_dvd_mul_left hcop hz_dvd
  rwa [add_comm] at hdiv

-- retrigger check
