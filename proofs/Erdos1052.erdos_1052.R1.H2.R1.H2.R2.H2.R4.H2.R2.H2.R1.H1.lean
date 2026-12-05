import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1
namespace OMA.Weed1052EvenOddPart
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  sum_udiv_eq_prod (sum_udiv_of_isUnitaryPerfect h).1.ne' ▸ (sum_udiv_of_isUnitaryPerfect h).2
theorem padic_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0 < padicValNat 2 n := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hself := prod_primeFactors_pow_self hn0
  by_contra ha
  have hodd : ¬ 2 ∣ n := fun h => absurd (one_le_padicValNat_of_dvd hn0 h) (by omega)
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hp2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
      obtain ⟨k, hk⟩ := (Nat.odd_iff.mpr (by omega) : Odd p).pow (n := n.factorization p)
      omega
    exact ((Finset.prod_const (2 : ℕ)).symm.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ hev)).trans hprod.dvd
  by_cases hc : 2 ≤ n.primeFactors.card
  · exact hodd (Nat.dvd_of_mul_dvd_mul_left (by decide) (pow_two 2 ▸ (pow_dvd_pow 2 hc).trans hdvd))
  · rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      rw [hp, Finset.prod_singleton] at hprod hself
      rw [show n = 1 by omega, Nat.primeFactors_one] at hp
      exact (Finset.singleton_ne_empty p) hp.symm
theorem two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [← Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_of_one_le_padicValNat ha, hn0⟩), Nat.factorization_def n Nat.prime_two] at hprod
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) :=
    ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), by
      rw [pow_succ', mul_assoc, ← hsplit, ← hprod, add_comm]⟩
  exact ((Nat.coprime_two_right.mpr ((Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one)).pow_right _).dvd_of_dvd_mul_left hdvd
end OMA.Weed1052EvenOddPart
open OMA.Weed1052EvenOddPart
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R2_H2_R1.H1 := by
  intro n hn
  have ha := padic_pos hn
  exact ⟨ha, two_pow_add_one_dvd hn ha⟩
