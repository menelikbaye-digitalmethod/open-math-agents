import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H2.R2.H2.R2.H1
(bounded 2-adic window v_2(n) <= 19 with squarefree q-suppliers yields min <= 20).
-/

open Finset
open scoped BigOperators

private lemma two_dvd_one_add_odd_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ k := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨m, hm⟩ := hodd.pow (n := k)
  exact ⟨m + 1, by omega⟩

private lemma sr_card_le_v2_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    S.card + R.card ≤ n.factorization 2 + 1 := by
  intro S R
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'
  have heq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := hprod.symm.trans hsum
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hsub : S ∪ R ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpR
    · exact (Finset.mem_filter.mp hpS).1
    · exact (Finset.mem_filter.mp hpR).1
  have h2dvd_each : ∀ p ∈ S ∪ R, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hp2 : p ≠ 2 := by
      rcases Finset.mem_union.mp hp with hpS | hpR
      · exact (Finset.mem_filter.mp hpS).2.1
      · exact (Finset.mem_filter.mp hpR).2.1
    exact two_dvd_one_add_odd_prime_pow hp_prime hp2
  have hdvd1 : 2 ^ (S ∪ R).card ∣ ∏ p ∈ S ∪ R, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
  have hdvd2 : ∏ p ∈ S ∪ R, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← heq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hdvd : 2 ^ (S ∪ R).card ∣ 2 * n := hdvd1.trans hdvd2
  have hle : (S ∪ R).card ≤ (2 * n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Finset.card_union_of_disjoint hdisj] at hle
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H2_R2_H2_R2.H1 := by
  refine ⟨20, ?_⟩
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _hv6 hv19 _hS4 q hqR _hvq2 _hsum1 _hgcd _hex hsmall
  have hcard_le : S.card + R.card ≤ n.factorization 2 + 1 := sr_card_le_v2_add_one hn
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  have hval_le1 : ∀ p ∈ S, (p + 1).factorization q ≤ 1 := by
    intro p hp
    by_contra hgt
    have hge2 : 2 ≤ (p + 1).factorization q := by omega
    have hdvd : q ^ 2 ∣ p + 1 :=
      (hq_prime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hge2
    have hle : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
    have hlt := hsmall p hp
    omega
  have hsum_le : ∑ p ∈ S, (p + 1).factorization q ≤ 20 := by
    calc ∑ p ∈ S, (p + 1).factorization q
        ≤ ∑ _p ∈ S, 1 := Finset.sum_le_sum hval_le1
      _ = S.card := by simp
      _ ≤ 20 := by omega
  exact (Nat.min_le_right _ _).trans hsum_le
