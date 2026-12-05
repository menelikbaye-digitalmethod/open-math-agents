import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1.R1.H4 (maxima 155..156)
by exact maximum (155 vs 156) and second-largest element cutoff. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1

open Finset

/-- Nine-element candidates of exact maximum 155 with all other elements at most 152. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 155 → 155 ∈ A → (∀ y ∈ A.erase 155, y ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 155 with second-largest element 153 or 154. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 155 → 155 ∈ A → (∃ y ∈ A.erase 155, 153 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 156 with all other elements at most 152. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∀ y ∈ A.erase 156, y ≤ 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 156 with second-largest element at least 153. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → 156 ∈ A → (∃ y ∈ A.erase 156, 153 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 h4 A hA hmax hc hsq hsum htwo
  obtain ⟨x0, hx0A, hx0⟩ := hmax
  have hne : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' hne
  have hMA : M ∈ A := max'_mem A hne
  have hM155 : 155 ≤ M := hx0.trans (le_max' A x0 hx0A)
  have hM156 : M ≤ 156 := (mem_Icc.mp (hA hMA)).2
  have hsubM : A ⊆ Icc 1 M := fun x hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩
  by_cases h155 : M ≤ 155
  · have heq : M = 155 := by omega
    have hA155 : A ⊆ Icc 1 155 := heq ▸ hsubM
    have hm155 : 155 ∈ A := heq ▸ hMA
    by_cases hb : ∃ y ∈ A.erase 155, 153 ≤ y
    · exact h2 A hA155 hm155 hb hc hsq hsum htwo
    · refine h1 A hA155 hm155 (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt
      exact hb ⟨y, hy, by omega⟩
  · have heq : M = 156 := by omega
    have hm156 : 156 ∈ A := heq ▸ hMA
    by_cases hb : ∃ y ∈ A.erase 156, 153 ≤ y
    · exact h4 A hA hm156 hb hc hsq hsum htwo
    · refine h3 A hA hm156 (fun y hy => ?_) hc hsq hsum htwo
      by_contra hgt
      exact hb ⟨y, hy, by omega⟩

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H4_R1
