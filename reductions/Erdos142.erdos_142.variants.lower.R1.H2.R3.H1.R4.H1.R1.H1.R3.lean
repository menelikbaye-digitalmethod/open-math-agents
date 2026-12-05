import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3

def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → k * S.card ≤ (k - 1) * (N + k - 1)

def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 2 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      4 * T.card ≤ 3 * (N + 3) →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2 * d ∈ T)).card ≤ 16 * T.card ^ 2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        2 * ((T.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ T)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1.H1 := by
  rintro hblk ⟨A, B, hA, hB, hcore⟩
  refine ⟨A, B, hA, hB, ?_⟩
  intro N T hN hsub hfree hpos
  exact hcore N T hN hsub hfree hpos (hblk 4 N T (by omega) hsub hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3
