import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3: a nonzero x whose prime factors are at most B with exponents at most d q is at most the product of (q+1)^(d q) over q <= B (factorization product, termwise comparison, then enlarge the index set).

namespace OMA.P_Erdos1052_smoothbound

theorem bound : ∀ (x B : ℕ) (d : ℕ → ℕ), x ≠ 0 →
    (∀ q ∈ x.primeFactors, q ≤ B) →
    (∀ q ∈ x.primeFactors, x.factorization q ≤ d q) →
    x ≤ ∏ q ∈ Finset.range (B+1), (q+1)^(d q) := by
  intro x B d hx hB hd
  have h1 : ∏ q ∈ x.primeFactors, q ^ (x.factorization q) = x := by
    have h := Nat.factorization_prod_pow_eq_self hx
    exact h
  have h2 : ∏ q ∈ x.primeFactors, q ^ (x.factorization q) ≤ ∏ q ∈ x.primeFactors, (q+1)^(d q) := by
    apply Finset.prod_le_prod
    · intro q _
      exact Nat.zero_le _
    · intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans (Nat.pow_le_pow_right (Nat.succ_pos q) (hd q hq))
  have h3 : ∏ q ∈ x.primeFactors, (q+1)^(d q) ≤ ∏ q ∈ Finset.range (B+1), (q+1)^(d q) := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro q hq
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB q hq))
    · intro q _ _
      exact Nat.one_le_pow _ _ (Nat.succ_pos q)
  calc x = ∏ q ∈ x.primeFactors, q ^ (x.factorization q) := h1.symm
    _ ≤ _ := h2
    _ ≤ _ := h3

end OMA.P_Erdos1052_smoothbound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos1052_smoothbound.bound
