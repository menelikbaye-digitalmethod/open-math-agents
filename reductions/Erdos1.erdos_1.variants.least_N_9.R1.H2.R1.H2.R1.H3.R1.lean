import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H2.R1.H3
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
second largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1

/-- Candidates with largest element 158, second largest 143 to 149. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 143 ≤ b → b ≤ 149 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 150 to 153. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 150 ≤ b → b ≤ 153 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 154 to 156. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 154 ≤ b → b ≤ 156 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 158, second largest 157. -/
def H4 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 158 ≤ a → a ≤ 158 → 157 ≤ b → b ≤ 157 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  by_cases c1 : b ≤ 149
  · exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  by_cases c2 : b ≤ 153
  · exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  by_cases c3 : b ≤ 156
  · exact h3 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum
  exact h4 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H2_R1_H3_R1
