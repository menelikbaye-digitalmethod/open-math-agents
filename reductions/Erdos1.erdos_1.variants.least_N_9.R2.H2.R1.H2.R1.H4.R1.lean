import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4 (exact maximum 160)
into four slices along the second-largest element. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

open Finset

/-- Nine-element candidates of exact maximum 160 with all other elements at most 151. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∀ y ∈ A.erase 160, y ≤ 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element in 152..153. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∃ y ∈ A.erase 160, 152 ≤ y) →
    (∀ y ∈ A.erase 160, y ≤ 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element in 154..155. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∃ y ∈ A.erase 160, 154 ≤ y) →
    (∀ y ∈ A.erase 160, y ≤ 155) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160 with second-largest element at least 156. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∃ y ∈ A.erase 160, 156 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hm hc hsq hsum htwo
  by_cases c3 : ∃ y ∈ A.erase 160, 156 ≤ y
  · exact h4 A hA hm c3 hc hsq hsum htwo
  · have hle2 : ∀ y ∈ A.erase 160, y ≤ 155 := by
      intro y hy; by_contra hgt; exact c3 ⟨y, hy, by omega⟩
    by_cases c2 : ∃ y ∈ A.erase 160, 154 ≤ y
    · exact h3 A hA hm c2 hle2 hc hsq hsum htwo
    · have hle1 : ∀ y ∈ A.erase 160, y ≤ 153 := by
        intro y hy; by_contra hgt; exact c2 ⟨y, hy, by omega⟩
      by_cases c1 : ∃ y ∈ A.erase 160, 152 ≤ y
      · exact h2 A hA hm c1 hle1 hc hsq hsum htwo
      · refine h1 A hA hm (fun y hy => ?_) hc hsq hsum htwo
        by_contra hgt; exact c1 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1
