import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H2 (exact maximum 153)
into three balanced slices by second-largest element (at most 149, 150..151, and 152). -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1

open Finset

/-- Nine-element candidates of exact maximum 153 with all other elements at most 149. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∀ y ∈ A.erase 153, y ≤ 149) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 153 with second-largest element 150 or 151. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∃ y ∈ A.erase 153, 150 ≤ y) →
    (∀ y ∈ A.erase 153, y ≤ 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 153 containing 152. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 152 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 A hA hm hc hsq hsum htwo
  by_cases h152 : 152 ∈ A
  · exact h3 A hA hm h152 hc hsq hsum htwo
  · have hle151 : ∀ y ∈ A.erase 153, y ≤ 151 := by
      intro y hy
      have hyA : y ∈ A := mem_of_mem_erase hy
      have hy_ne153 : y ≠ 153 := (mem_erase.mp hy).1
      have hy_ne152 : y ≠ 152 := fun he => h152 (he ▸ hyA)
      have hy_le : y ≤ 153 := (mem_Icc.mp (hA hyA)).2
      omega
    by_cases hb150 : ∃ y ∈ A.erase 153, 150 ≤ y
    · exact h2 A hA hm hb150 hle151 hc hsq hsum htwo
    · refine h1 A hA hm (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt; exact hb150 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1
