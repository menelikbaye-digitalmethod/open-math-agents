import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R3.H1

Split the 2-adic valuation balance over `R` and `S` and verify `4 ∣ 1 + q ^ (2k + 1)` when `q % 4 = 3`.

Credit: @DPS0340
-/

namespace ProofR2H1R3H1R2H3R3H1

private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma odd_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have hsum := prod_eq_2n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let O := n.primeFactors.erase 2
  have hO_eq : O = S ∪ R := by
    ext p
    simp only [O, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard : S.card + R.card = O.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hdisj]
  have htwo_dvd_O : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (odd_one.add_odd hodd.pow).two_dvd
  have hO_dvd_all : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hpow_dvd : 2 ^ O.card ∣ 2 * n := htwo_dvd_O.trans hO_dvd_all
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr hpow_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  change S.card + R.card ≤ n.factorization 2 + 1
  omega

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3.H1 := by
  intro n hn
  dsimp only
  intro h4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hcnt := odd_count_le hn
  change S.card + R.card ≤ n.factorization 2 + 1 at hcnt
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_2n hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_eq] at hv
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    rw [hk]
    have hpow4 : q ^ (2 * k + 1) % 4 = 3 := by
      have hsq : (q * q) % 4 = 1 := by rw [Nat.mul_mod, hq4]; try norm_num
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hq4]
      try norm_num
    have h4dvd : 2 ^ 2 ∣ 1 + q ^ (2 * k + 1) := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
  exact ⟨ha3, by omega, hgeR, hgeS, hR3⟩

end ProofR2H1R3H1R2H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3.H1 :=
  ProofR2H1R3H1R2H3R3H1.h1
