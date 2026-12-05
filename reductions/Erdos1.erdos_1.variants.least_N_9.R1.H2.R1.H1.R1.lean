import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H1
-- Credit: @alanglinais7

/-! The step asks for a subset-sum collision in every screened nine-element
candidate whose largest element lies between 149 and 155. The exhaustive
search behind it grows quickly with the largest element (about 0.6, 7, 30 and
84 million innermost evaluations for the four ranges below), so the step is
split by the largest element into pieces that can each be searched, or split
again, on their own. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1

/-- The screened candidates with largest element 149. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 149 ≤ a → a ≤ 149 → 143 ≤ b → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 150 or 151. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 150 ≤ a → a ≤ 151 → 143 ≤ b → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 152 or 153. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 152 ≤ a → a ≤ 153 → 143 ≤ b → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Largest element 154 or 155. -/
def H4 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 154 ≤ a → a ≤ 155 → 143 ≤ b → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 a b C ha ha' hb hba hC hCs hx hsq hsum
  have hcases : a ≤ 149 ∨ (150 ≤ a ∧ a ≤ 151) ∨ (152 ≤ a ∧ a ≤ 153) ∨ 154 ≤ a := by omega
  rcases hcases with h | h | h | h
  · exact h1 a b C ha h hb hba hC hCs hx hsq hsum
  · exact h2 a b C h.1 h.2 hb hba hC hCs hx hsq hsum
  · exact h3 a b C h.1 h.2 hb hba hC hCs hx hsq hsum
  · exact h4 a b C h ha' hb hba hC hCs hx hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H1_R1
