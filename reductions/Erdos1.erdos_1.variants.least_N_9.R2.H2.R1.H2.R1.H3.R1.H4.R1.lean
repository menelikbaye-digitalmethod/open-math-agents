import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1

/-! Splits the maximum-159 slice with second-largest element 156, 157, or 158.
The ranges follow the merged searches. Search references are suffixes of files under
`proofs/Erdos1.erdos_1.variants.least_N_9.R1.H2.R1.H3.R1`. The shared certified
lower bound of 130 on the third-largest element handles smaller values.
Times are Mac estimates from the search counts and shared setup.
H1 and H2 need compact chunk declarations to fit the proof size limit. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H4_R1

open Finset

/-- Second largest 156, third largest at most 153.
Search comes from `.H3.R1.H3.R1.H1.lean` and `.H3.R1.H3.R1.H2.lean`
(49.4 million search units, about 11–14 minutes). -/
def H1 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 156 → (∀ value ∈ tail, value ≤ 153) →
    let candidate := insert 159 (insert 156 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 156 with third largest 154–155, or 157 with third largest at most 153.
Search comes from `.H3.R1.H3.R1.H3.lean`, `.H4.R1.H1.R1.H1.lean`, and `.H4.R1.H1.R1.H2.lean`
(53.3 million search units, about 11–15 minutes). -/
def H2 : Prop :=
  ∀ (second : ℕ) (tail : Finset ℕ), tail.card = 7 → tail ⊆ Ico 1 second →
    ((second = 156 ∧ (∃ value ∈ tail, 154 ≤ value)) ∨
      (second = 157 ∧ (∀ value ∈ tail, value ≤ 153))) →
    let candidate := insert 159 (insert second tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 157 with third largest 154–156, or 158 with third largest at most 145.
Search comes from `.H4.R1.H1.R1.H3.lean` and `.H4.R1.H2.R1.H1.lean`
(38.9 million search units, about 9–12 minutes). -/
def H3 : Prop :=
  ∀ (second : ℕ) (tail : Finset ℕ), tail.card = 7 → tail ⊆ Ico 1 second →
    ((second = 157 ∧ (∃ value ∈ tail, 154 ≤ value)) ∨
      (second = 158 ∧ (∀ value ∈ tail, value ≤ 145))) →
    let candidate := insert 159 (insert second tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

/-- Second largest 158, third largest 146–157.
Search comes from `.H4.R1.H2.R1.H2.lean` and `.H4.R1.H2.R1.H3.lean`
(45.8 million search units, about 10–13 minutes). -/
def H4 : Prop :=
  ∀ tail : Finset ℕ, tail.card = 7 → tail ⊆ Ico 1 158 → (∃ value ∈ tail, 146 ≤ value) →
    let candidate := insert 159 (insert 158 tail)
    87381 ≤ (∑ value ∈ candidate, value ^ 2) → 511 ≤ candidate.sum id →
    2 ≤ (candidate.filter (96 ≤ ·)).card →
    ∃ left ⊆ candidate, ∃ right ⊆ candidate, left ≠ right ∧ left.sum id = right.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3 h4 candidate hsub hmax hex hcard hsq hsum hcount
  obtain ⟨witness, hwitness, hwitness_ge⟩ := hex
  let rest := candidate.erase 159
  have hrest : rest.Nonempty := ⟨witness, hwitness⟩
  obtain ⟨second, hsecond, hsecond_max⟩ : ∃ second ∈ rest, ∀ value ∈ rest, value ≤ second :=
    ⟨rest.max' hrest, max'_mem rest hrest, fun value hvalue => le_max' rest value hvalue⟩
  have hsecond_ge : 156 ≤ second := hwitness_ge.trans (hsecond_max witness hwitness)
  have hsecond_le : second ≤ 158 := by
    have hsecond_bound := (mem_Icc.mp (hsub (mem_of_mem_erase hsecond))).2
    have hsecond_ne := (mem_erase.mp hsecond).1
    omega
  let tail := rest.erase second
  have htail_card : tail.card = 7 := by
    have hrest_card : rest.card = 8 := by
      change (candidate.erase 159).card = 8
      rw [card_erase_of_mem hmax, hcard]
    change (rest.erase second).card = 7
    rw [card_erase_of_mem hsecond, hrest_card]
  have htail_sub : tail ⊆ Ico 1 second := by
    intro value hvalue
    have hvalue_rest := mem_of_mem_erase hvalue
    have hvalue_candidate : value ∈ candidate := mem_of_mem_erase hvalue_rest
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hsub hvalue_candidate)).1,
      lt_of_le_of_ne (hsecond_max value hvalue_rest) (mem_erase.mp hvalue).1⟩
  have hrestore : insert 159 (insert second tail) = candidate := by
    change insert 159 (insert second (rest.erase second)) = candidate
    rw [insert_erase hsecond]
    exact insert_erase hmax
  have tail_le {bound : ℕ} (h : ¬ ∃ value ∈ tail, bound + 1 ≤ value) :
      ∀ value ∈ tail, value ≤ bound := by
    intro value hvalue
    by_contra hgt
    exact h ⟨value, hvalue, by omega⟩
  rw [← hrestore] at hsq hsum hcount ⊢
  rcases (show second = 156 ∨ second = 157 ∨ second = 158 by omega) with rfl | rfl | rfl
  · by_cases hthird : ∃ value ∈ tail, 154 ≤ value
    · exact h2 156 tail htail_card htail_sub (Or.inl ⟨rfl, hthird⟩) hsq hsum hcount
    · exact h1 tail htail_card htail_sub (tail_le hthird) hsq hsum hcount
  · by_cases hthird : ∃ value ∈ tail, 154 ≤ value
    · exact h3 157 tail htail_card htail_sub (Or.inl ⟨rfl, hthird⟩) hsq hsum hcount
    · exact h2 157 tail htail_card htail_sub (Or.inr ⟨rfl, tail_le hthird⟩) hsq hsum hcount
  · by_cases hthird : ∃ value ∈ tail, 146 ≤ value
    · exact h4 tail htail_card htail_sub hthird hsq hsum hcount
    · exact h3 158 tail htail_card htail_sub (Or.inr ⟨rfl, tail_le hthird⟩) hsq hsum hcount

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H4_R1
