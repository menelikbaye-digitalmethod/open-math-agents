import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1

/-! Split the second-largest-150 case by the third-largest element: 147..149, 144..146, or at most 143. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H2_R1

open Finset

/-- The second-largest element is 150 and the third-largest lies in [147, 149]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 152) →
    (∃ x ∈ A, 147 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 152 ∨ x = 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 150 and the third-largest lies in [144, 146]. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 152) →
    (∃ x ∈ A, 144 ≤ x ∧ x ≤ 146) →
    (∀ x ∈ A, 146 < x → x = 152 ∨ x = 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 150 and the third-largest is at most 143. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 152) →
    (∀ x ∈ A, 143 < x → x = 152 ∨ x = 150) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 A hA h152 h150 hsec hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 152 := fun x hx => (mem_Icc.mp (hA hx)).2
  by_cases c1 : ∃ x ∈ A, 147 ≤ x ∧ x ≤ 149
  · exact h1 A hA h152 h150 hsec c1
      (fun x hx h => by have := hle x hx; have := hsec x hx; omega) hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (147 ≤ x ∧ x ≤ 149) := fun x hx h => c1 ⟨x, hx, h⟩
  by_cases c2 : ∃ x ∈ A, 144 ≤ x ∧ x ≤ 146
  · exact h2 A hA h152 h150 hsec c2
      (fun x hx h => by have := hle x hx; have := hsec x hx; have := n1 x hx; omega) hc hsq hsum htwo
  have n2 : ∀ x ∈ A, ¬ (144 ≤ x ∧ x ≤ 146) := fun x hx h => c2 ⟨x, hx, h⟩
  exact h3 A hA h152 h150 hsec
    (fun x hx h => by have := hle x hx; have := hsec x hx; have := n1 x hx; have := n2 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H2_R1
