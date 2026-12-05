import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1

/-!
# Odd prime factors of unitary perfect numbers

The unitary divisor sum is a product over prime powers. Isolating the factor at 2 gives
the product identity for the odd part. Counting powers of 2 in the individual factors
bounds the number of odd primes in the specified residue classes.
-/

namespace OMA.UnitaryPerfectOddComponents

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

lemma odd_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hnum : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul_up hn
  have hden : ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  have hfull : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) /
            (p : ℚ) ^ n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        rw [one_add_div (pow_ne_zero _ hp0), add_comm ((p : ℚ) ^ n.factorization p) 1]
      _ = 2 := by
        rw [Finset.prod_div_distrib, hnum, hden, mul_div_cancel_right₀ _ hn0]
  rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at hfull
  norm_num only [Nat.cast_ofNat] at hfull
  have hpow : (2 : ℚ) ^ padicValNat 2 n ≠ 0 := by positivity
  rw [one_add_div hpow, div_mul_eq_mul_div₀, div_eq_iff hpow] at hfull
  exact (eq_div_iff (by positivity)).2 ((mul_comm _ _).trans hfull)

lemma component_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hq : q ∈ n.primeFactors.erase 2) :
    q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) := by
  have hd : q ^ n.factorization q ∣ 2 * n := (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
  rw [← prod_eq_two_mul_up hn, ← Finset.mul_prod_erase _ _ h2,
    ← Finset.mul_prod_erase _ _ hq, Nat.factorization_def n Nat.prime_two] at hd
  have hc : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by simp
  exact hc.dvd_of_dvd_mul_left (by simpa only [mul_left_comm] using hd)

lemma component_weight {p e : ℕ} (hp : Odd p) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) + (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤
      (1 + p ^ e).factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
  by_cases h8 : e = 1 ∧ p % 8 = 7
  · have h4 : e = 1 ∧ p % 4 = 3 := ⟨h8.1, by omega⟩
    rw [if_pos h8, if_pos h4, h8.1, pow_one]
    change 8 ∣ 1 + p
    omega
  · rw [if_neg h8, add_zero]
    by_cases h4 : e = 1 ∧ p % 4 = 3
    · rw [if_pos h4, h4.1, pow_one]
      change 4 ∣ 1 + p
      omega
    · rw [if_neg h4]
      change 2 ∣ 1 + p ^ e
      rw [add_comm, ← even_iff_two_dvd]
      exact hp.pow.add_one

end OMA.UnitaryPerfectOddComponents

open OMA.UnitaryPerfectOddComponents

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H1_R1.H3 := by
  intro n hn _ _ _ _ ha _ hsum _
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
    omega
  refine ⟨odd_product hn h2, fun q hq => component_dvd hn h2 hq, ?_⟩
  rw [hsum]
  calc
    _ = ∑ p ∈ n.primeFactors.erase 2, (1 +
          (if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
          (if n.factorization p = 1 ∧ p % 8 = 7 then 1 else 0)) := by
        simp [Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun p hp =>
      component_weight ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
        (Finset.ne_of_mem_erase hp))
