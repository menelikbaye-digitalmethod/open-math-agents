import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum.Prime

namespace OddWeirdBound

open Finset
open scoped BigOperators

private lemma smallest_prime_product (S : Finset ℕ) (hc : S.card = 12)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 < p) :
    20496326086283047 ≤ ∏ p ∈ S, p := by
  let T : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
  have hTc : T.card = 12 := by decide
  have hTp : (∏ p ∈ T, p) = 20496326086283047 := by decide
  have hTsmall : ∀ p ∈ T, p ≤ 47 := by decide
  have hSlarge : ∀ p ∈ S \ T, 47 ≤ p := by
    intro p hm
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
    obtain ⟨prime, gt⟩ := hp p hs
    by_contra! lt
    have census : ∀ q : Fin 48, q.val.Prime → 5 < q.val → q.val ∈ T := by decide
    exact ht (census ⟨p, by omega⟩ prime gt)
  have hcard : (T \ S).card = (S \ T).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hTc.trans hc.symm)
  have hsmall : (∏ p ∈ T \ S, p) ≤ 47 ^ (T \ S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hTsmall p (mem_sdiff.mp hm).1)
  have hlarge : 47 ^ (S \ T).card ≤ ∏ p ∈ S \ T, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hSlarge
  rw [← hTp]
  calc
    (∏ p ∈ T, p) = (∏ p ∈ T \ S, p) * ∏ p ∈ T ∩ S, p := by
      simpa using (Finset.prod_sdiff (f := id) (inter_subset_left : T ∩ S ⊆ T)).symm
    _ ≤ (∏ p ∈ S \ T, p) * ∏ p ∈ T ∩ S, p := by
      rw [hcard] at hsmall
      exact Nat.mul_le_mul_right _ (hsmall.trans hlarge)
    _ = ∏ p ∈ S, p := by
      rw [inter_comm]
      simpa using Finset.prod_sdiff (f := id) (inter_subset_left : S ∩ T ⊆ S)

theorem five_exponent_le_six {n : ℕ} (hn : n < 10 ^ 21) (odd : Odd n)
    (noThree : ¬ 3 ∣ n) (hc : n.primeFactors.card = 13) :
    n.factorization 5 ≤ 6 := by
  by_contra! h
  have h5 : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let S := n.primeFactors.erase 5
  have hS : S.card = 12 := by simp [S, Finset.card_erase_of_mem h5, hc]
  have hprime : ∀ p ∈ S, p.Prime ∧ 5 < p := by
    intro p hm
    obtain ⟨ne, hp⟩ := Finset.mem_erase.mp hm
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨pr, ?_⟩
    have p2 := pr.two_le
    have noTwo := odd.not_two_dvd_nat
    by_contra! le
    have cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact noTwo pd
    · exact noThree pd
    · exact (by decide : ¬ Nat.Prime 4) pr
    · exact ne rfl
  have hlow := smallest_prime_product S hS hprime
  have hpow : (5 : ℕ) ^ 7 ≤ 5 ^ n.factorization 5 := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hrest : (∏ p ∈ S, p) ≤ ∏ p ∈ S, p ^ n.factorization p := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hp' := (Finset.mem_erase.mp hp).2
    have hpos : 0 < n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp'
      omega
    simpa using (Nat.pow_le_pow_right (hprime p hp).1.pos hpos : p ^ 1 ≤ p ^ n.factorization p)
  have hprod : (∏ p ∈ S, p ^ n.factorization p) * 5 ^ n.factorization 5 = n := by
    rw [show (∏ p ∈ S, p ^ n.factorization p) * 5 ^ n.factorization 5 =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p from Finset.prod_erase_mul _ _ h5]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self odd.pos.ne'
  have bound := Nat.mul_le_mul (hlow.trans hrest) hpow
  rw [hprod] at bound
  omega

end OddWeirdBound

-- Credit: @Haruzame0
-- The least possible product of the twelve other prime factors rules out exponent seven or larger.
-- The remaining range splits into four exact exponents with different finite search sizes.
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 13 → n.factorization 5 = 3 → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 13 → n.factorization 5 = 4 → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 13 → n.factorization 5 = 5 → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 13 → n.factorization 5 = 6 → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h3 h4 h5 h6 n hn ho ha hp noThree hc he
  have bound := OddWeirdBound.five_exponent_le_six hn ho noThree hc
  have cases : n.factorization 5 = 3 ∨ n.factorization 5 = 4 ∨
      n.factorization 5 = 5 ∨ n.factorization 5 = 6 := by omega
  rcases cases with h | h | h | h
  · exact h3 n hn ho ha hp noThree hc h
  · exact h4 n hn ho ha hp noThree hc h
  · exact h5 n hn ho ha hp noThree hc h
  · exact h6 n hn ho ha hp noThree hc h

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1
