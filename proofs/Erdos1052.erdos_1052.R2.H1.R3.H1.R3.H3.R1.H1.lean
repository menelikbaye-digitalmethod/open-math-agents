import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H1

* `3 ≤ a`: each simple odd prime `p` contributes the even factor `1 + p` to
  `∏ (1 + p ^ e) = 2 n`, so `2 ^ |S| ∣ 2 n`, and `|S| ≥ 4` gives `2 ^ 3 ∣ n`.
* `1 + 2 ^ a` is the factor of `∏ (1 + p ^ e) = 2 n` at `p = 2`. It divides
  `2 n = m * 2 ^ (a + 1)` with `m = n / 2 ^ a`, and it is odd, so it divides `m`.
* `9 ≤ 2 ^ a + 1` from `a ≥ 3`.

An earlier PR for this step, #49647 (by DPS0340), was turned away by the static gate before the
reduction was merged, so its Lean was never compiled.
-/

-- Credit: @596050

namespace OMAProofR2H1R3H1R3H3R1H1

open OMA.R_Erdos1052_erdos_1052_R2

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    3 ≤ n.factorization 2 ∧
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
    9 ≤ 2 ^ n.factorization 2 + 1 := by
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hprodN : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hn0]
    exact (sum_udiv_of_isUnitaryPerfect hn).2
  have ha3 : 3 ≤ n.factorization 2 := by
    have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
    have h1 : ∏ p ∈ S, (1 + p ^ n.factorization p) ∣
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h2 : ∏ _p ∈ S, (2 : ℕ) ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
      obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp'.2.1).pow (n := n.factorization p)
      show (2 : ℕ) ∣ 1 + p ^ n.factorization p
      exact ⟨k + 1, by omega⟩
    rw [Finset.prod_const] at h2
    have h3 : 2 ^ 4 ∣ 2 * n :=
      (pow_dvd_pow 2 hS).trans (h2.trans (h1.trans (dvd_of_eq hprodN)))
    have h4 : 2 ^ 3 ∣ n := by
      have h5 : 2 * 2 ^ 3 ∣ 2 * n := by
        rw [show (2 : ℕ) * 2 ^ 3 = 2 ^ 4 by norm_num]
        exact h3
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h5
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprodN
  have hd : 2 ^ n.factorization 2 ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  set m := n / 2 ^ n.factorization 2 with hm
  have hnm : n = 2 ^ n.factorization 2 * m := (Nat.mul_div_cancel' hd).symm
  have hdvd1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hsplit]
    exact dvd_mul_right _ _
  have h2n : 2 * n = m * 2 ^ (n.factorization 2 + 1) := by
    calc 2 * n = 2 * (2 ^ n.factorization 2 * m) := by rw [← hnm]
      _ = m * 2 ^ (n.factorization 2 + 1) := by ring
  have hdvd2 : 1 + 2 ^ n.factorization 2 ∣ m * 2 ^ (n.factorization 2 + 1) := by
    rw [← h2n]
    exact hdvd1
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    omega
  have hc2 : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ hc2
  have hdm : 1 + 2 ^ n.factorization 2 ∣ m := hcop.dvd_of_dvd_mul_right hdvd2
  have h8n : 8 ≤ 2 ^ n.factorization 2 := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha3
  refine ⟨ha3, ?_, by omega⟩
  rw [add_comm]
  exact hdm

end OMAProofR2H1R3H1R3H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H1 := by
  intro n hn hS
  exact OMAProofR2H1R3H1R3H3R1H1.core n hn hS
