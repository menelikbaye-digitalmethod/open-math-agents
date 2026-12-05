import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-! Separate the classified squarefree odd parts from the remaining valuation problem. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2

/-- Graham's classification of unitary perfect numbers with squarefree odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ^ 2 ∣ n) →
    n = 6 ∨ n = 60 ∨ n = 87360

/-- The remaining family has a repeated odd prime factor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      padicValNat 3 (p + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H2 := by
  rintro hG ⟨B, hB⟩
  let S := (6 : ℕ).primeFactors ∪ (60 : ℕ).primeFactors ∪ (87360 : ℕ).primeFactors
  refine ⟨max B (S.sup (fun p => padicValNat 3 (p + 1))), ?_⟩
  intro n hn p hp hr he
  by_cases h : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n
  · exact (hB n hn h p hp hr he).trans (le_max_left _ _)
  · have hc := hG n hn (fun q hq hodd hd => h ⟨q, hq, hodd, hd⟩)
    have hmem : p ∈ S := by
      simp only [S, Finset.mem_union]
      rcases hc with rfl | rfl | rfl
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr hp
    exact (Finset.le_sup (f := fun q => padicValNat 3 (q + 1)) hmem).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2
