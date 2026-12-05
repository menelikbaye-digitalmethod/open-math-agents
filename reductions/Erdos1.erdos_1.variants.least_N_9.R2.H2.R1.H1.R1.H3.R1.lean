import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H3 (exact maximum 154)
into three balanced slices by the second-largest element (at most 150, 151..152, and 153). -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1

open Finset

/-- Nine-element candidates of exact maximum 154 with all other elements at most 150. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → (∀ y ∈ A.erase 154, y ≤ 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 154 with second-largest element 151 or 152. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → (∃ y ∈ A.erase 154, 151 ≤ y) →
    (∀ y ∈ A.erase 154, y ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 154 containing 153. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 153 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 A hA hm154 hc hsq hsum htwo
  by_cases h153 : 153 ∈ A
  · exact h3 A hA hm154 h153 hc hsq hsum htwo
  · have hle152 : ∀ y ∈ A.erase 154, y ≤ 152 := by
      intro y hy
      have hyA : y ∈ A := mem_of_mem_erase hy
      have hy_ne154 : y ≠ 154 := (mem_erase.mp hy).1
      have hy_ne153 : y ≠ 153 := fun he => h153 (he ▸ hyA)
      have hy_le : y ≤ 154 := (mem_Icc.mp (hA hyA)).2
      omega
    by_cases hb151 : ∃ y ∈ A.erase 154, 151 ≤ y
    · exact h2 A hA hm154 hb151 hle152 hc hsq hsum htwo
    · refine h1 A hA hm154 (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt
      exact hb151 ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1
