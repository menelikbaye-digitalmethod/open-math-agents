import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1

-- A repeated odd prime needs two copies in the unitary divisor sum product.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q ≠ 1 →
      q ^ 2 ∣ 1 + 2 ^ n.factorization 2 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ^ 2 ∣ 1 + 2 ^ n.factorization 2 → q ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r) → q ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4.H1 := by
  rintro h ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc q hq hm hd
  obtain ⟨hp, hodd, he⟩ := Finset.mem_filter.mp hq
  rcases h n hn q hp hodd he with hs | hr
  · exact (hA n hn hc q hq hm hs).trans (le_max_left _ _)
  · exact (hB n hn hc q hq hm hd hr).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1
