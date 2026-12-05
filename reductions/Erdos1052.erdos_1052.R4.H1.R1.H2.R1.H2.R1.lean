import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R1

/-- Uniformly few distinct two-adic orders occur among the successors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (S.image (fun p => (p + 1).factorization 2)).card ≤ A

/-- Bound the multiplicity within any one two-adic order. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ∀ k : ℕ, ((1 + q).primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ (p + 1).factorization 2 = k)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn q hq hodd hone
  let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let orders := S.image (fun p => (p + 1).factorization 2)
  let fiber := fun k : ℕ => (1 + q).primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ (p + 1).factorization 2 = k)
  have cover : S ⊆ orders.biUnion fiber := by
    intro p hp
    obtain ⟨hdiv, htwo, hexp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hp,
      Finset.mem_filter.mpr ⟨hdiv, htwo, hexp, rfl⟩⟩
  exact (Finset.card_le_card cover).trans
    ((Finset.card_biUnion_le_card_mul orders fiber B
      (fun k _ => hB n hn q hq hodd hone k)).trans
        (Nat.mul_le_mul_right B (hA n hn q hq hodd hone)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R1
