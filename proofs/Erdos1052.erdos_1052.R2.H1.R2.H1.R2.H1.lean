import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H1

Using `sum_udiv_of_isUnitaryPerfect`, `sum_udiv_eq_prod`, and `prod_primeFactors_pow_self`:
1. Every odd prime in `R ∪ S` contributes a factor of 2 to `∏ (1 + p ^ e_p) = 2 * n`, forcing
   `S.card + R.card ≤ n.factorization 2 + 1`, hence `R.card + 3 ≤ n.factorization 2` and `3 ≤ a`.
2. Every `q ∈ R` divides `n` with `n.factorization q ≠ 1`, so `2 ≤ n.factorization q`.
3. Splitting `n.primeFactors` into `{2}`, `R`, `S` yields the exact balance identity.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R2H1

open OMA.R_Erdos1052_erdos_1052_R2

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2dvd_each : ∀ p ∈ R ∪ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 := hodd_part ▸ hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp'
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (R.card + S.card) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisjRS]
    have h1 : ∏ _p ∈ R ∪ S, (2 : ℕ) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hsub_pf : R ∪ S ⊆ n.primeFactors := by
    rw [← hodd_part]; exact Finset.erase_subset 2 _
  have hpow2_2n : 2 ^ (R.card + S.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (R ∪ S) n.primeFactors _ hsub_pf)
  have hcnt : S.card + R.card ≤ n.factorization 2 + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (R.card + S.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have hRcnt : R.card + 3 ≤ n.factorization 2 := by omega
  have he2 : ∀ q ∈ R, 2 ≤ n.factorization q := by
    intro q hq
    obtain ⟨hqpf, _, hqne1⟩ := Finset.mem_filter.mp hq
    have hpos := (Nat.prime_of_mem_primeFactors hqpf).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hqpf)
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hprod_lhs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) := by
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hprod_rhs : 2 * n =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisjRS]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1, pow_succ]
    ring
  have hbal : (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) := by
    rw [← hprod_lhs, ← hprod_rhs, hsum]
  exact ⟨ha3, hRcnt, he2, hbal⟩

end ProofR2H1R2H1R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H1 :=
  ProofR2H1R2H1R2H1.h1
