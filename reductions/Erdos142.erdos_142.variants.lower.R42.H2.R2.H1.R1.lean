import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1

/-- A finite progression theorem at inverse-square logarithmic density. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ C : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
    C * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- Dyadic counting bounds with a square-summable density control reciprocal mass. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (C : ℝ),
    (∀ (j : ℕ) (S : Finset ℕ), S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
      (∀ n ∈ S, n ∈ A) → (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ C * (2 : ℝ) ^ j) →
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2.H1 := by
  intro hfinite hsum A k hk he hdiv
  obtain ⟨C, hC⟩ := hfinite k hk he
  by_contra hfree
  apply hdiv
  apply hsum A C
  intro j S hbox hA
  apply le_of_not_gt
  intro hlarge
  obtain ⟨a, d, hd, h⟩ := hC j S hbox hlarge
  exact hfree ⟨a, d, hd, fun i hi => hA _ (h i hi)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1
