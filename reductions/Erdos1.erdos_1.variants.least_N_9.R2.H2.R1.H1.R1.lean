import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H1 (maxima 152..156) by the
exact maximum element into 152, 153, 154, and 155..156. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

open Finset

/-- Nine-element candidates of exact maximum 152. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 153. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 154. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of maximum 155 or 156. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 156 → (∃ x ∈ A, 155 ≤ x) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4 A hA hmax hc hsq hsum htwo
  obtain ⟨x0, hx0A, hx0⟩ := hmax
  have hne : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' hne
  have hMA : M ∈ A := max'_mem A hne
  have hM152 : 152 ≤ M := hx0.trans (le_max' A x0 hx0A)
  have hM156 : M ≤ 156 := (mem_Icc.mp (hA hMA)).2
  have hsubM : A ⊆ Icc 1 M := fun x hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩
  by_cases h152 : M ≤ 152
  · have heq : M = 152 := by omega
    exact h1 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  by_cases h153 : M ≤ 153
  · have heq : M = 153 := by omega
    exact h2 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  by_cases h154 : M ≤ 154
  · have heq : M = 154 := by omega
    exact h3 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  · exact h4 A hA ⟨M, hMA, by omega⟩ hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1
