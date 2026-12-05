import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41

/-! Prime powers and the exponent of two in unitary perfect numbers coprime to three. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_none dvd_two_mul_of_src dvd_of_dvd_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R41.H1 := by
  intro n hn h3
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)
  have hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    intro p
    change p ∈ n.primeFactors.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hrest⟩
      exact ⟨Nat.prime_of_mem_primeFactors hp, hrest⟩
    · rintro ⟨hp, hp2, hsq⟩
      have hdiv : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn.2.ne'⟩, hp2, hsq⟩
  refine ⟨Nat.even_iff.mpr (branch_none hn hS h3).1,
    le_trans (by decide : 50 ≤ 125) (lower_bound hn hS h3), ?_⟩
  intro p hp _
  have hzero : ¬ 3 ∣ p ^ n.factorization p :=
    fun hd => h3 (hd.trans (Nat.ordProj_dvd n p))
  have hnext : ¬ 3 ∣ 1 + p ^ n.factorization p :=
    fun hd => h3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src hn hp hd))
  omega
