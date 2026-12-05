import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.Helpers

theorem mod4c1052_two_pow_mod (v : ℕ) (hv : v ≠ 0) : 2 ^ v % 4 ≠ 3 := by
  obtain ⟨t, ht⟩ : 2 ∣ 2 ^ v := dvd_pow_self 2 hv
  omega

theorem mod4c1052_filter_eq (n : ℕ) :
    (n.primeFactors.filter (fun p => p ≠ 2)).filter (fun p => p ^ n.factorization p % 4 = 3)
      = n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3) := by
  rw [Finset.filter_filter]
  apply Finset.filter_congr
  intro p hp
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    have hv : n.factorization 2 ≠ 0 := by
      have h' := Nat.mem_primeFactors.1 hp
      exact (Nat.Prime.factorization_pos_of_dvd h'.1 h'.2.2 h'.2.1).ne'
    exact mod4c1052_two_pow_mod _ hv h

theorem mod4c1052_weight_dvd (n p : ℕ) (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2)) :
    2 ^ (if p ^ n.factorization p % 4 = 3 then 2 else 1) ∣ 1 + p ^ n.factorization p := by
  rw [Finset.mem_filter] at hp
  have hpp := (Nat.mem_primeFactors.1 hp.1).1
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp.2).pow
  have hodd' := Nat.odd_iff.1 hodd
  split_ifs with h3
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  · rw [pow_one]
    omega

theorem mod4c1052_weight_sum (n : ℕ) :
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
        (if p ^ n.factorization p % 4 = 3 then 2 else 1)
      = (n.primeFactors.filter (fun p => p ≠ 2)).card
        + (n.primeFactors.filter (fun p => p ^ n.factorization p % 4 = 3)).card := by
  rw [← mod4c1052_filter_eq n,
    Finset.card_filter (fun p => p ^ n.factorization p % 4 = 3)
      (n.primeFactors.filter (fun p => p ≠ 2)),
    Finset.card_eq_sum_ones (n.primeFactors.filter (fun p => p ≠ 2)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> rfl

theorem mod4c1052_main : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1 := by
  intro n hn
  have hn0 := hn.2
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hsub : n.primeFactors.filter (fun p => p ≠ 2) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hd1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p)
      ∣ 2 * n := by
    rw [← hform]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hd2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2),
      2 ^ (if p ^ n.factorization p % 4 = 3 then 2 else 1)
      ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => mod4c1052_weight_dvd n p hp)
  rw [Finset.prod_pow_eq_pow_sum, mod4c1052_weight_sum] at hd2
  have hd3 := dvd_trans hd2 hd1
  have h2n : 2 * n ≠ 0 := by omega
  have hv := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2n).1 hd3
  rw [Nat.factorization_mul (by norm_num) hn0.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hv
  omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R1.H1 :=
  OMA.Helpers.mod4c1052_main
-- Re-run after the statement or reduction merged upstream.
