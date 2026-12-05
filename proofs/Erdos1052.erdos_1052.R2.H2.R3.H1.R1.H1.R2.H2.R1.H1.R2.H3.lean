import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R1.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R1.H1.R2
-- Credit: @cristianuibar

open Finset

namespace CardOdd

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

lemma odd_primes (c a : ℕ) (hc : Odd c) (ha : 1 ≤ a) (hc0 : c ≠ 0) :
    ((2 ^ a * c).primeFactors.erase 2) = c.primeFactors := by
  ext q
  constructor
  · intro hq
    rw [mem_erase, Nat.mem_primeFactors] at hq
    obtain ⟨hq2, hqP, hqdiv, -⟩ := hq
    have hcop : Nat.Coprime q (2 ^ a) := by
      rw [Nat.coprime_pow_right_iff (by omega : 0 < a)]
      exact (Nat.coprime_primes hqP Nat.prime_two).2 hq2
    exact Nat.mem_primeFactors.2 ⟨hqP, hcop.dvd_of_dvd_mul_left hqdiv, hc0⟩
  · intro hq
    have hqP : q.Prime := (Nat.mem_primeFactors.1 hq).1
    have hqdiv : q ∣ c := (Nat.mem_primeFactors.1 hq).2.1
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 hqdiv)
    rw [mem_erase, Nat.mem_primeFactors]
    exact ⟨hq2, hqP, dvd_mul_of_dvd_right hqdiv _, by positivity⟩

lemma one_le_odd (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    1 ≤ (1 + q ^ e).factorization 2 := by
  have ho : Odd q := hq.odd_of_ne_two hq2
  apply (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1
  rw [← even_iff_two_dvd, add_comm]
  exact (ho.pow).add_one

lemma card_c (c a : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    c.primeFactors.card ≤
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hc) ⟨0, rfl⟩
  have hP := odd_primes c a hc ha hc0
  rw [← hP, card_eq_sum_ones]
  rw [Nat.factorization_prod (fun q _ => by omega), Finset.sum_apply']
  have hsub : (2 ^ a * c).primeFactors.erase 2 ⊆ (2 ^ a * c).primeFactors := erase_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  refine sum_le_sum ?_
  intro q hq
  rw [mem_erase] at hq
  have hqP : q.Prime := (Nat.mem_primeFactors.1 hq.2).1
  exact one_le_odd q ((2 ^ a * c).factorization q) hqP hq.1

lemma card_S (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    S.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
  have hne := ne_two c a S ha hS
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply', card_eq_sum_ones]
  refine sum_le_sum ?_
  intro p hp
  have hp' := (hS p hp).1
  have ho : Odd p := hp'.eq_two_or_odd'.resolve_left (hne p hp)
  apply (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1
  rw [← even_iff_two_dvd]
  exact odd_one.add_odd ho

theorem solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2.H3 := by
  intro c a S hc ha hS h
  have ha1 : 1 ≤ a := by omega
  have hb := budget c a S hc ha1 hS h
  have hc' := card_c c a hc ha1
  have hS' := card_S c a S ha1 hS
  omega

end CardOdd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2.H3 :=
  CardOdd.solution

