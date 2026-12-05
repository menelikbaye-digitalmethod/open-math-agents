import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H2.R1.H2 (exact maximum 158,
second-largest element 152 or 153) by the exact second-largest element and by a threshold
on the third-largest element. Each of the four cases is one kernel-checked search of about
ten to eleven million nodes with the free-mask engine used for the maximum 152 slices; the moment
hypotheses of the parent step are not needed and are dropped. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Maximum 158, second-largest element 152, every further element at most 145. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 152 ∈ A → (∀ y ∈ A.erase 158, y ≤ 152) →
    (∀ y ∈ (A.erase 158).erase 152, y ≤ 145) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 152, third-largest element at least 146. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 152 ∈ A → (∀ y ∈ A.erase 158, y ≤ 152) →
    (∃ y ∈ (A.erase 158).erase 152, 146 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 153, every further element at most 145. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 153 ∈ A → (∀ y ∈ A.erase 158, y ≤ 153) →
    (∀ y ∈ (A.erase 158).erase 153, y ≤ 145) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Maximum 158, second-largest element 153, third-largest element at least 146. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → 153 ∈ A → (∀ y ∈ A.erase 158, y ≤ 153) →
    (∃ y ∈ (A.erase 158).erase 153, 146 ≤ y) → A.card = 9 →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 A hA hm hex hle hc _ _ _
  by_cases h153 : 153 ∈ A
  · by_cases c : ∃ y ∈ (A.erase 158).erase 153, 146 ≤ y
    · exact h4 A hA hm h153 hle c hc
    · refine h3 A hA hm h153 hle (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩
  · obtain ⟨y, hy, hy152⟩ := hex
    have hy153 := hle y hy
    have hyA : y ∈ A := mem_of_mem_erase hy
    have hyne : y ≠ 153 := fun e => h153 (e ▸ hyA)
    have hyeq : y = 152 := by omega
    have h152 : 152 ∈ A := hyeq ▸ hyA
    have hle' : ∀ z ∈ A.erase 158, z ≤ 152 := by
      intro z hz
      have hz153 := hle z hz
      have hzne : z ≠ 153 := fun e => h153 (e ▸ mem_of_mem_erase hz)
      omega
    by_cases c : ∃ y ∈ (A.erase 158).erase 152, 146 ≤ y
    · exact h2 A hA hm h152 hle' c hc
    · refine h1 A hA hm h152 hle' (fun y hy => ?_) hc
      by_contra hgt
      exact c ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1_H2_R1
