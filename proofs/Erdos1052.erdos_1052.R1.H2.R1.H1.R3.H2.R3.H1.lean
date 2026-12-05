import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H1: the rational balance of a unitary perfect n.
-- n is even: otherwise every factor 1 + p ^ a of the balance product 2 n is even, so n has at most one
-- prime factor, which the balance equation rules out. Dividing the balance equation by n gives a
-- product of 1 + p ^ (-a) over the prime powers exactly dividing n equal to 2; splitting off the
-- prime 2 gives the stated identity, and since 1 + 2 ^ (-a) <= 3 / 2 the odd product is at least 4 / 3.

namespace OMAStepE1052RationalBalance

open Finset

theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  have hodd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have heach : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h2 hp
    have hpo : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hpo
    exact ⟨k + 1, by omega⟩
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ heach
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 4 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, Finset.prod_empty] at hbal
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hne : n.primeFactors.Nonempty := by
      rw [hp]
      exact Finset.singleton_nonempty p
    rw [hp, Finset.prod_singleton] at hbal hprod
    have hn1 : n = 1 := by omega
    rw [hn1, Nat.primeFactors_one] at hne
    exact Finset.not_nonempty_empty hne

theorem rat_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  have h2 := two_mem hn
  have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha : 0 < n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2n
  have hx : ∀ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p ≠ 0 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  have hQ : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have hc1 : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hc2 : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast hprod
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    calc ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
        = ∏ p ∈ n.primeFactors,
            ((1 + (p : ℚ) ^ n.factorization p) * ((p : ℚ) ^ n.factorization p)⁻¹) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [add_mul, one_mul, mul_inv_cancel₀ (hx p hp)]
          ring
      _ = 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hc1, hc2]
          exact mul_inv_cancel_right₀ hn0 2
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) h2
  rw [hQ] at hsplit
  simp only [Nat.cast_ofNat, hfac] at hsplit
  have hv : 1 ≤ padicValNat 2 n := by
    rw [← hfac]
    exact ha
  have h2v : (2 : ℚ) ≤ 2 ^ padicValNat 2 n := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) hv
  have hinv : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2v
  have hX1 : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.one_le_prod (fun p _ => by
      have : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
      linarith)
  refine ⟨hv, hsplit, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right
    (show (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 3 / 2 by linarith)
    (show (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) by
      linarith)
  linarith

end OMAStepE1052RationalBalance

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H1 :=
  fun n hn => OMAStepE1052RationalBalance.rat_balance hn
