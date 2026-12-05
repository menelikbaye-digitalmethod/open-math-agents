import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H2

1. `2 ^ a + 1 ∣ n / 2 ^ a` and repeated-prime cross-divisibility follow from split balance.
2. For each `p` with `p + 1 ≠ 2 ^ (p + 1).factorization 2`, the odd part `ordCompl[2] (p + 1)`
   exceeds `1`, so its smallest prime factor `r` is an odd prime dividing `p + 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H2R2H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro n hn ha4 S _
  dsimp only
  set P := (n.primeFactors.erase 2) \ S
  intro hbal
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have h2mul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  refine ⟨hcop2.dvd_of_dvd_mul_left hdvd2n, fun q hq => ?_, fun p hp => ?_⟩
  · have hqdvd : q ^ n.factorization q ∣
        (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
      rw [hbal]
      exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
    rw [← Finset.mul_prod_erase S (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
    have hrearr : (1 + 2 ^ padicValNat 2 n) *
        ((1 + q ^ n.factorization q) * ∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) =
        (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) := by
      ring
    rw [hrearr] at hqdvd
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
    exact hcop.dvd_of_dvd_mul_left hqdvd
  · obtain ⟨_, hne⟩ := Finset.mem_filter.mp hp
    have hm_eq := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hm_ne1 : ordCompl[2] (p + 1) ≠ 1 := by
      intro h1; rw [h1, mul_one] at hm_eq; exact hne hm_eq.symm
    refine ⟨(ordCompl[2] (p + 1)).minFac, Nat.minFac_prime hm_ne1, ?_, ?_⟩
    · intro h2
      have h2dvd : 2 ∣ ordCompl[2] (p + 1) := by
        conv_lhs => rw [← h2]
        exact Nat.minFac_dvd _
      have hpow1 : 2 ^ ((p + 1).factorization 2 + 1) ∣ p + 1 := by
        rw [pow_succ]
        conv_rhs => rw [← hm_eq]
        exact Nat.mul_dvd_mul_left _ h2dvd
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp hpow1
      omega
    · exact (Nat.minFac_dvd _).trans ⟨2 ^ (p + 1).factorization 2, by rw [mul_comm, hm_eq]⟩

end ProofR1H2R1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H2 :=
  ProofR1H2R1H2R2H2R2H2.h2
