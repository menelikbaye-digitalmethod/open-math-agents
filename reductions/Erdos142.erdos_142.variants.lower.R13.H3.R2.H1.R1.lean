import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1

/-- A quantitative finite progression estimate at dyadic scales. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∃ C : ℝ, ∀ j : ℕ, ∀ S : Finset ℕ,
    S ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    (S.card : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2

/-- Summing inverse squares over dyadic scales controls reciprocal mass. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) [DecidablePred (· ∈ A)] (C : ℝ),
    (∀ j : ℕ, (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card : ℝ)
      ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) →
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H1 := by
  classical
  intro hfinite hsum k hk hm A hfree
  obtain ⟨C, hC⟩ := hfinite k hk hm
  apply hsum A C
  intro j
  apply hC j _ (Finset.filter_subset _ _)
  rintro ⟨a, d, hd, h⟩
  exact hfree ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (h i hi)).2⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1
