import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H2

1. Four simple odd primes force `2 ^ 4 ∣ 2 * n`, so `3 ≤ n.factorization 2` and
   `1 + 2 ^ (-a) ≤ 9 / 8`.
2. Every `q ∈ R` is odd, at least `3`, and has exponent at least `2`, so `odd_square_tail R 3`
   bounds `∏ q ∈ R, (1 + q ^ (-e_q)) ≤ 4 / 3`.
3. Combining these bounds with the rational abundancy product `= 2` forces
   `(4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + p ^ (-1))`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H2R2H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 hrat
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have h2dvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    have h1 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      have hodd : Odd (p ^ n.factorization p) := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    simpa [Finset.prod_const] using h1
  have h2pow_2n : 2 ^ S.card ∣ 2 * n := by
    rw [← hsum]
    exact h2dvdS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors _ (Finset.filter_subset _ _))
  have ha3 : 3 ≤ n.factorization 2 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ S.card ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr h2pow_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have hRterm : ∀ q ∈ R, 1 + ((q : ℚ) ^ n.factorization q)⁻¹ ≤ 1 + ((q : ℚ) ^ 2)⁻¹ := by
    intro q hq
    obtain ⟨hqpf, hq2, hqne1⟩ := Finset.mem_filter.mp hq
    have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hqpos : 0 < n.factorization q := hqpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqpf)
    have hqe2 : 2 ≤ n.factorization q := by omega
    have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqpr.one_lt.le
    have hqQpos : (0 : ℚ) < (q : ℚ) := by linarith
    have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hqQpos) (pow_le_pow_right₀ hqQ hqe2)
    linarith
  have hRtail : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 4 / 3 := by
    have ht := odd_square_tail R 3 (by decide) (fun q hq => by
      obtain ⟨hqpf, hq2, _⟩ := Finset.mem_filter.mp hq
      have hqpr := Nat.prime_of_mem_primeFactors hqpf
      have h2le := hqpr.two_le
      exact ⟨by omega, hqpr.odd_of_ne_two hq2⟩)
    norm_num at ht
    exact ht
  have hRle : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 :=
    (Finset.prod_le_prod (fun _ _ => by positivity) hRterm).trans hRtail
  have heven : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have hRnn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hSnn : 0 ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hprod12 : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 3 / 2 := by
    have hmul := mul_le_mul heven hRle hRnn (by norm_num : (0 : ℚ) ≤ 9 / 8)
    linarith
  have hSge : (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    nlinarith only [hrat, hprod12, hSnn]
  exact ⟨ha3, hRle, hSge⟩

end ProofR2H1R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2.H2 :=
  ProofR2H1R2H2R2H2.h2
