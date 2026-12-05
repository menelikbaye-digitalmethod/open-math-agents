import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2

-- Bound the number of distinct components supplying a factor of three.
def H1 : Prop :=
  ∃ A C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → A < padicValNat 2 n →
    (n.primeFactors.filter (fun q => 3 ∣ q ^ n.factorization q + 1)).card ≤ C

-- Bound the multiplicity supplied by any individual component.
def H2 : Prop :=
  ∃ A D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → A < padicValNat 2 n →
    ∀ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2.H1 := by
  rintro ⟨A, C, hC⟩ ⟨E, D, hD⟩
  refine ⟨max (max A E) (C * D), ?_⟩
  intro n hn hd
  by_cases ha : padicValNat 2 n ≤ max A E
  · exact (min_le_left _ _).trans (ha.trans (le_max_left _ _))
  have hcount := hC n hn hd (by omega)
  have hdepth := hD n hn hd (by omega)
  have hbal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  simp_rw [Nat.add_comm 1] at hbal
  let S := n.primeFactors.filter (fun q => 3 ∣ q ^ n.factorization q + 1)
  have hsum : (∑ q ∈ S, (q ^ n.factorization q + 1).factorization 3) = n.factorization 3 := by
    calc
      _ = ∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization 3 :=
        sum_filter_of_ne (fun _ _ => Nat.dvd_of_factorization_pos)
      _ = _ := by
        rw [← Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero (q ^ n.factorization q)),
          hbal, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
  apply (min_le_right _ _).trans
  apply le_trans _ (le_max_right _ _)
  rw [← hsum]
  calc
    _ ≤ ∑ _q ∈ S, D := sum_le_sum fun q hq => hdepth q (mem_filter.mp hq).1
    _ = S.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D hcount

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H1_R1
