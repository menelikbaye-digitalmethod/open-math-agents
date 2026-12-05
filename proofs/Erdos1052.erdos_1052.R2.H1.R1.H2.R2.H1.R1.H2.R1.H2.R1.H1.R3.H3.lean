import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R3

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H3.lean of this repository (Apache 2.0), adapted to this identical step.
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3
-- Credit: @muhuuh (uses sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod, prod_primeFactors_pow_self and
-- equal_support_of_cross_product from the ancestor reduction Erdos1052.erdos_1052.R2)
-- First a unitary perfect n is even (for odd n all factors 1 + p^e of 2n are even). Splitting 2, the repeated
-- and the simple odd primes off the balance gives K · ∏_S (1 + p) = M · ∏_S p for the simple set S, and the
-- hypothesis gives K · ∏_T (1 + p) = M · ∏_T p. Cross-multiplying and cancelling K·M yields the cross-product
-- equation of equal_support_of_cross_product, so S = T.

namespace OMA.MW109345

open Finset

lemma balance (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  exact hs

/-- A unitary perfect number is even: for odd n every factor 1 + p^e of 2n is even, so n has at most
one prime factor, and both n = 1 and n = q^e contradict the balance. -/
lemma two_dvd (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hb := balance n hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  by_contra hodd
  have hall : ∀ p ∈ n.primeFactors, Odd p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
      (by rintro rfl; exact hodd (Nat.dvd_of_mem_primeFactors hp))
  have h2pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hb, ← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨k, hk⟩ := (Odd.pow (hall p hp) : Odd (p ^ n.factorization p))
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ n.primeFactors.card) n :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd)))
  have hle : n.primeFactors.card ≤ 1 := by
    have h1 := Nat.le_of_dvd (by norm_num) (hcop.dvd_of_dvd_mul_right h2pow)
    by_contra h
    push_neg at h
    have : 2 ^ 2 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hb hself
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    have hqmem : q ∈ n.primeFactors := by rw [hq]; exact Finset.mem_singleton_self q
    have hqp := Nat.prime_of_mem_primeFactors hqmem
    have he : 1 ≤ n.factorization q :=
      hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqmem)
    have hq2 : 2 ≤ q ^ n.factorization q := le_trans hqp.two_le (Nat.le_self_pow (by omega) q)
    rw [hq, Finset.prod_singleton] at hb hself
    omega

/-- The balance with 2, the repeated odd primes and the simple odd primes separated. -/
lemma s_balance (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ((1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q))) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      (2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q)) * (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd n hn, hn0⟩
  have hb := balance n hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have hA : (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hB : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have split : ∀ f : ℕ → ℕ, ∏ p ∈ n.primeFactors, f p =
      f 2 * ((∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p)) := by
    intro f
    rw [← Finset.mul_prod_erase _ f h2,
      ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => n.factorization p ≠ 1),
      hA, hB]
  have e1 := split (fun p => 1 + p ^ n.factorization p)
  have e2 := split (fun p => p ^ n.factorization p)
  have c1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  have c2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  rw [c1, hb] at e1
  rw [c2, hself] at e2
  linarith [e1, e2]

end OMA.MW109345

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro n hn T hT hbalT
  have hS := OMA.MW109345.s_balance n hn
  have hKpos : 0 < (1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) :=
    Nat.mul_pos (by positivity) (Finset.prod_pos (fun _ _ => by positivity))
  have hMpos : 0 < 2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (by positivity) (Finset.prod_pos (fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos _)))
  generalize (1 + 2 ^ n.factorization 2) * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) = K at hS hbalT hKpos
  generalize 2 * (2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) = M at hS hbalT hMpos
  have hcross : K * M * ((∏ p ∈ T, p) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      K * M * ((∏ p ∈ T, (1 + p)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
    calc K * M * ((∏ p ∈ T, p) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))
        = (K * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) * (M * ∏ p ∈ T, p) := by ring
      _ = (M * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) * (K * ∏ p ∈ T, (1 + p)) := by
        rw [hS, hbalT]
      _ = K * M * ((∏ p ∈ T, (1 + p)) * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by ring
  have hbal := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hKpos hMpos) hcross
  have hPs : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p.Prime ∧ p ≠ 2 :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  exact (OMA.R_Erdos1052_erdos_1052_R2.equal_support_of_cross_product hPs hT hbal).symm
