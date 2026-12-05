import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H2

1. Rational abundancy splitting at `2` and `3` gives the `24 / 17` lower bound.
2. `¬ Squarefree (n / 2 ^ a)` supplies an odd prime with `p ^ 2 ∣ n`, giving `S.Nonempty`.
3. Every prime dividing `2 ^ a + 1` is odd and divides `2 * n`, giving `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H2R3H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro n hn hnsq ha4 hf3 S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h3mem : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.mpr ⟨by decide, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, haeq, ← Finset.mul_prod_erase _ _ h3mem, hf3, ← mul_assoc] at hratio
  have h43 : (1 : ℚ) + (((3 : ℕ) : ℚ) ^ 1)⁻¹ = 4 / 3 := by norm_num
  rw [h43] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 17 / 16 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 4)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha4)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h24 : (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    nlinarith only [hratio, h2le, hrest_nn]
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have hnot2_div : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
    intro hd
    have hpow1 : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      rw [pow_succ]
      have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n := Nat.mul_div_cancel' h2pow
      conv_rhs => rw [← hmul]
      exact Nat.mul_dvd_mul_left _ hd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
    rw [Nat.factorization_def n Nat.prime_two] at hle
    omega
  have hSne : S.Nonempty := by
    by_contra hnot
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hsq
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnot2_div ((dvd_mul_right 2 2).trans hsq)
    have hpsq_n : p ^ 2 ∣ n := by
      have hsq' : p ^ 2 ∣ n / 2 ^ padicValNat 2 n := by simpa [pow_two] using hsq
      exact hsq'.trans (Nat.div_dvd_of_dvd h2pow)
    exact hnot ⟨p, (hS p).mpr ⟨hp, hp2, hpsq_n⟩⟩
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left
      (hqdvd.trans hdvd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn0⟩⟩
  exact ⟨h24, hSne, hsub⟩

end ProofR1H2R1H2R2H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H2 :=
  ProofR1H2R1H2R2H2R3H2.h2
