import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H3_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      ∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        t < q → q ∣ 1 + t ^ n.factorization t →
        (∃ r ∈ n.primeFactors, r ≠ t ∧ q ∣ 1 + r ^ n.factorization r) → min q (n.factorization 2) ≤ B

def H2 : Prop :=
  ∀ K : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ K}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1.H3 := by
  rintro ⟨K, hK⟩ hfinite
  obtain ⟨M, hM⟩ := (hfinite K).bddAbove
  refine ⟨max K M, ?_⟩
  intro n hn hc q hq hmax t ht hlt hd hr
  rcases min_le_iff.mp (hK n hn hc q hq hmax t ht hlt hd hr) with h | h
  · exact h.trans (le_max_left _ _)
  · have hnM : n ≤ M := hM ⟨hn, h⟩
    exact (Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hq).1).trans
      (hnM.trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H3_R1
