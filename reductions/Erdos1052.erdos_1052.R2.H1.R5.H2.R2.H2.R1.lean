import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1

def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → q.Prime → 0 < e → p ∣ 1 + q ^ e →
    p ∣ 1 + q ^ (e % (p - 1))

def H2 : Prop :=
  ∀ p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ p ∣ 1 + q)).card ≤ K

def H3 : Prop :=
  ∀ p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2.H2 := by
  intro hmod hsimple hrepeated p
  obtain ⟨A, hA⟩ := hsimple p
  obtain ⟨B, hB⟩ := hrepeated p
  refine ⟨A + B, ?_⟩
  intro n hn hfour hp hodd hrep
  specialize hA n hn hfour hp hodd hrep
  specialize hB n hn hfour hp hodd hrep
  apply le_trans _ (Nat.add_le_add hA hB)
  apply le_trans (Finset.card_le_card _) (Finset.card_union_le _ _)
  intro q hq
  obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
  by_cases he : n.factorization q = 1
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, he, by simpa [he] using hd⟩)
  · apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨hq, he, hmod p q _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) (by
        have := Finsupp.mem_support_iff.mp (show q ∈ n.factorization.support from hq)
        omega) hd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1
