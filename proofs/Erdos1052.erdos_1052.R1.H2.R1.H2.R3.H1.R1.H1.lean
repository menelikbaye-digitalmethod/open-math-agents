import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R1.H1

Identify `S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)` from `hS`,
split `prod_eq_two_mul hn` over `{2}`, `S`, `P`, and deduce `S.card + P.card ≤ padicValNat 2 n + 1`
from the factor of 2 contributed by each odd prime.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H1R1H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro n hn ha4 S hS
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hS_eq : S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hp2, hsq⟩
      have hge2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hsq
      exact ⟨⟨hp, (dvd_pow_self p (by decide)).trans hsq, hn0⟩, hp2, by omega⟩
    · rintro ⟨⟨hp, hpn, _⟩, hp2, hne1⟩
      have hpos := hp.factorization_pos_of_dvd hn0 hpn
      exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  have hodd_part : n.primeFactors.erase 2 = S ∪ P := by
    rw [hS_eq]
    ext p
    simp only [P, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S P := by
    rw [hS_eq]
    refine Finset.disjoint_left.mpr fun p hpS hpP => ?_
    exact (Finset.mem_filter.mp hpS).2.2 (Finset.mem_filter.mp hpP).2.2
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hprod_rhs : 2 * n =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj]
    have hP1 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP1, pow_succ]
    ring
  have hbal : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
    rw [← hprod_lhs, ← hprod_rhs, hsum]
  have h2dvd_each : ∀ p ∈ S ∪ P, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp (hodd_part.symm ▸ hp)
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (S.card + P.card) ∣ ∏ p ∈ S ∪ P, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have h1 : ∏ _p ∈ S ∪ P, (2 : ℕ) ∣ ∏ p ∈ S ∪ P, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hpow2_2n : 2 ^ (S.card + P.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (S ∪ P) n.primeFactors _
      (hodd_part ▸ Finset.erase_subset 2 _))
  have hcnt : S.card + P.card ≤ padicValNat 2 n + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (S.card + P.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, haeq] at hv
    omega
  exact ⟨hbal, hcnt⟩

end ProofR1H2R1H2R3H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1.H1 :=
  ProofR1H2R1H2R3H1R1H1.h1
