import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1

/-! Splits Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2 (maxima 157..160) by the
exact maximum element into 157, 158, 159, and 160. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1

open Finset

/-- Nine-element candidates of exact maximum 157. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 157 → 157 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 158. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 158 → 158 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 159. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Nine-element candidates of exact maximum 160. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 A hA hmax hc hsq hsum htwo
  obtain ⟨x0, hx0A, hx0⟩ := hmax
  have hne : A.Nonempty := card_pos.mp (by omega)
  let M := A.max' hne
  have hMA : M ∈ A := max'_mem A hne
  have hM157 : 157 ≤ M := hx0.trans (le_max' A x0 hx0A)
  have hM160 : M ≤ 160 := (mem_Icc.mp (hA hMA)).2
  have hsubM : A ⊆ Icc 1 M := fun x hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, le_max' A x hx⟩
  by_cases h157 : M ≤ 157
  · have heq : M = 157 := by omega
    exact h1 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  by_cases h158 : M ≤ 158
  · have heq : M = 158 := by omega
    exact h2 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  by_cases h159 : M ≤ 159
  · have heq : M = 159 := by omega
    exact h3 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo
  · have heq : M = 160 := by omega
    exact h4 A (heq ▸ hsubM) (heq ▸ hMA) hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1
