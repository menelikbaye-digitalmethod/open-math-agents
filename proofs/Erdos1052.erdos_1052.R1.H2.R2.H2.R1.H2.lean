import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1
-- Credit: @harrisonsmoove
-- Shorter proof. It uses the lemmas proved in the merged root reduction Erdos1052.erdos_1052.R1
-- (prod_eq_two_mul, prod_primeFactors_pow_self, card_odd_primeFactors_le) and works with the
-- statement's own S and R instead of restating their filters.

open OMA.R_Erdos1052_erdos_1052_R1 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H2 := by
  intro n hn h h5 S R
  have m : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩
  have e : n.primeFactors.erase 2 = R ∪ S := by
    ext
    simp only [S, R, mem_erase, mem_union, mem_filter]
    tauto
  have d : Disjoint R S := disjoint_filter.2 fun _ _ a b => a.2 b.2
  have c := card_odd_primeFactors_le hn
  have b := prod_eq_two_mul hn
  have s := prod_primeFactors_pow_self hn.2.ne'
  rw [filter_ne', e, card_union_of_disjoint d] at c
  rw [← mul_prod_erase _ _ m, e, prod_union d, Nat.factorization_def n Nat.prime_two] at b s
  have u : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
    prod_congr rfl fun p q => by rw [(mem_filter.1 q).2.2, pow_one]
  have w : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    prod_congr rfl fun p q => by rw [(mem_filter.1 q).2.2, pow_one]
  rw [u] at b
  rw [w] at s
  refine ⟨by omega, Nat.mem_primeFactors.2 ⟨Nat.prime_five, h5, hn.2.ne'⟩, ?_, by omega⟩
  rw [pow_succ]
  linarith
