import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R3

def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → k * S.card ≤ (k - 1) * (N + k - 1)

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      4 * S.card ≤ 3 * (N + 3) →
      S.card ^ 3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2 * d ∈ S)).card →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        (3 / 2 : ℝ) * ((S.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H2 := by
  rintro hblk ⟨A, B, hA, hB, hcore⟩
  refine ⟨A, B, hA, hB, ?_⟩
  intro N S hN hsub hfree hpos
  exact hcore N S hN hsub hfree hpos (hblk 4 N S (by omega) hsub hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R3
