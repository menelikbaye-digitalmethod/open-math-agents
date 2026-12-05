import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ) (t q e : ℕ), t ∈ S → q.Prime →
    q ^ e ∣ ∏ r ∈ S, f r →
    (∀ r ∈ S, r ≠ t → ¬ q ∣ f r) → q ^ e ∣ f t

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      ∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        t < q → q ^ n.factorization q ∣ 1 + t ^ n.factorization t → q ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      ∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        t < q → q ∣ 1 + t ^ n.factorization t →
        (∃ r ∈ n.primeFactors, r ≠ t ∧ q ∣ 1 + r ^ n.factorization r) → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4.H2 := by
  rintro hsole ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc q hq hm t ht hlt hd
  by_cases h : ∃ r ∈ n.primeFactors, r ≠ t ∧ q ∣ 1 + r ^ n.factorization r
  · exact (hB n hn hc q hq hm t ht hlt hd h).trans (le_max_right _ _)
  · apply LE.le.trans (hA n hn hc q hq hm t ht hlt ?_) (le_max_left _ _)
    apply hsole n.primeFactors (fun r => 1 + r ^ n.factorization r) t q _
      (Finset.mem_filter.mp ht).1 (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    · obtain ⟨hp, he⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hp.ne'] at he
      rw [he]
      exact (Nat.ordProj_dvd n q).mul_left 2
    · intro r hr hrt hdiv
      exact h ⟨r, hr, hrt, hdiv⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1
