import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ^ 2 ∣ 1 + s) ∨ (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∃ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), s ≠ t ∧ q ∣ 1 + s ∧ q ∣ 1 + t)

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ^ 2 ∣ 1 + s) → q ≤ C

def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
        r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
      (∃ s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), ∃ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), s ≠ t ∧ q ∣ 1 + s ∧ q ∣ 1 + t) → q ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4.H3 := by
  rintro hsplit ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc q hq hm hall _
  obtain ⟨hqmem, _, hne⟩ := Finset.mem_filter.mp hq
  have hp := (Nat.prime_of_mem_primeFactors hqmem).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors hqmem)
  rcases hsplit n hn q hqmem (by omega) hall with h | h
  · exact (hA n hn hc q hq hm hall h).trans (le_max_left _ _)
  · exact (hB n hn hc q hq hm hall h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1
