import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H1.R2
-- Credit: @cristianuibar

open Finset

namespace Mod8Count

lemma ne_two (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, p ≠ 2 := by
  intro p hp rfl
  exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)

lemma budget (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (h : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hc) ⟨0, rfl⟩
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hc)
  have hne := ne_two c a S ha hS
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    prod_ne_zero_iff.2 fun q _ => by omega
  have hX : (∏ p ∈ S, (1 + p)) ≠ 0 := prod_ne_zero_iff.2 fun q _ => by omega
  have hY : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun q hq => (hS q hq).1.ne_zero
  have hY2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finset.sum_apply']
    refine sum_eq_zero ?_
    intro q hq
    rw [(hS q hq).1.factorization, Finsupp.single_apply, if_neg (hne q hq)]
  have hR : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hY, Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul (by positivity) hc0]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, hc2, hY2]
    ring
  have hL :
      ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p))).factorization 2 =
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 +
        (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_mul hu hX, Finsupp.add_apply]
  rw [← hL, h, hR]

lemma weighted (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
  have hne := ne_two c a S ha hS
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply', card_eq_sum_ones,
    card_eq_sum_ones, sum_filter, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro p hp
  have hp' := (hS p hp).1
  have ho : Odd p := hp'.eq_two_or_odd'.resolve_left (hne p hp)
  have h1 : 1 ≤ (1 + p).factorization 2 := by
    apply (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1
    rw [← even_iff_two_dvd]
    exact odd_one.add_odd ho
  by_cases h8 : p % 8 = 7
  · rw [if_pos h8]
    have h3 : 3 ≤ (1 + p).factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1
      omega
    omega
  · rw [if_neg h8]
    omega

theorem solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2.H2 := by
  intro c a S hc ha hS h
  have ha1 : 1 ≤ a := by omega
  have hb := budget c a S hc ha1 hS h
  have hw := weighted c a S ha1 hS
  omega

end Mod8Count

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2.H2 :=
  Mod8Count.solution
