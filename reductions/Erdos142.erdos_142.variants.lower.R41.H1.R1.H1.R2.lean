import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2

open Real

/-- Fourth-power density saving at dyadic scales for ten-term progression avoidance. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (A : Finset ℕ),
    A ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ A) →
    (A.card : ℝ) * ((j : ℝ) + 1) ^ 4 ≤ K * (2 : ℝ) ^ j

/-- A dyadic counting estimate implies a uniform bound for the logarithmic
weight, by comparison on each block with the inverse-square series. -/
def H2 : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ T : Finset ℕ,
    (∀ j : ℕ, ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) *
      ((j : ℝ) + 1) ^ 4 ≤ K * (2 : ℝ) ^ j) →
    ∑ x ∈ T, (log (x : ℝ)) ^ 2 / x ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1.H1 := by
  rintro ⟨K, hK, hcount⟩ hsum
  obtain ⟨C, hC⟩ := hsum K hK
  refine ⟨C, ?_⟩
  intro T hfree
  apply hC
  intro j
  apply hcount j _ Finset.inter_subset_right
  rintro ⟨a, d, hd, hmem⟩
  exact hfree ⟨a, d, hd, fun i hi => (Finset.mem_inter.mp (hmem i hi)).1⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2
