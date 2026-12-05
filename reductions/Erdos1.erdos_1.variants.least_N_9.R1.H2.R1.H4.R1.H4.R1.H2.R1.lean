import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H4_R1

-- Reduction Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H4.R1.H4.R1.H2.R1 of step Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H4.R1.H4.R1.H2
-- Credit: @alanglinais7

/-! The exhaustive collision search for this slice of screened nine-element
candidates is too large for one kernel check, so the slice is cut along the
third largest element into pieces of bounded search size. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-- Candidates with largest element 160, second largest 159, third largest 128 to 143. -/
def H1 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 160 ≤ a → a ≤ 160 → 159 ≤ b → b ≤ 159 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 128 ≤ x) → (∀ x ∈ C, x ≤ 143) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 160, second largest 159, third largest 144 to 151. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 160 ≤ a → a ≤ 160 → 159 ≤ b → b ≤ 159 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 144 ≤ x) → (∀ x ∈ C, x ≤ 151) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 160, second largest 159, third largest 152 to 157. -/
def H3 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 160 ≤ a → a ≤ 160 → 159 ≤ b → b ≤ 159 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 152 ≤ x) → (∀ x ∈ C, x ≤ 157) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

/-- Candidates with largest element 160, second largest 159, third largest 158. -/
def H4 : Prop :=
  ∀ (a b : ℕ) (C : Finset ℕ), 160 ≤ a → a ≤ 160 → 159 ≤ b → b ≤ 159 → b < a →
    C.card = 7 → C ⊆ Finset.Ico 1 b → (∃ x ∈ C, 158 ≤ x) → (∀ x ∈ C, x ≤ 158) →
    87381 ≤ (∑ x ∈ insert a (insert b C), x^2) → 511 ≤ (insert a (insert b C)).sum id →
    ∃ S ⊆ insert a (insert b C), ∃ T ⊆ insert a (insert b C), S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 a b C ha0 ha1 hb0 hb1 hba hC hCs hx hsq hsum
  have hall : ∀ x ∈ C, x ≤ 158 := fun x hm => by
    have := Finset.mem_Ico.mp (hCs hm); omega
  by_cases c4 : ∃ x ∈ C, 158 ≤ x
  · exact h4 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs c4 hall hsq hsum
  have hall : ∀ x ∈ C, x ≤ 157 := fun x hm => by
    by_contra hc; exact c4 ⟨x, hm, by omega⟩
  by_cases c3 : ∃ x ∈ C, 152 ≤ x
  · exact h3 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs c3 hall hsq hsum
  have hall : ∀ x ∈ C, x ≤ 151 := fun x hm => by
    by_contra hc; exact c3 ⟨x, hm, by omega⟩
  by_cases c2 : ∃ x ∈ C, 144 ≤ x
  · exact h2 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs c2 hall hsq hsum
  have hall : ∀ x ∈ C, x ≤ 143 := fun x hm => by
    by_contra hc; exact c2 ⟨x, hm, by omega⟩
  exact h1 a b C (by omega) (by omega) (by omega) (by omega) hba hC hCs hx hall hsq hsum

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R1_H2_R1_H4_R1_H4_R1_H2_R1
