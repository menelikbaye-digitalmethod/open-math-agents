import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1

/-! Split the case (second-largest 152, third-largest at most 149) of maximum 154 by the third-largest
element: 148..149, 145..147, 142..144, or at most 141. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Finset

/-- The second-largest element is 152 and the third-largest lies in [148, 149]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∃ x ∈ A, 148 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 152 and the third-largest lies in [145, 147]. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∃ x ∈ A, 145 ≤ x ∧ x ≤ 147) →
    (∀ x ∈ A, 147 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 152 and the third-largest lies in [142, 144]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∃ x ∈ A, 142 ≤ x ∧ x ≤ 144) →
    (∀ x ∈ A, 144 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 152 and the third-largest is at most 141. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 154 → 154 ∈ A → 152 ∈ A → (∀ x ∈ A, 152 < x → x = 154) →
    (∀ x ∈ A, 141 < x → x = 154 ∨ x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 A hA hM hs hsec hthird hc hsq hsum htwo
  by_cases c1 : ∃ x ∈ A, 148 ≤ x ∧ x ≤ 149
  · exact h1 A hA hM hs hsec c1
      (fun x hx h => by have := hthird x hx; omega)
      hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (148 ≤ x ∧ x ≤ 149) := fun x hx h => c1 ⟨x, hx, h⟩
  by_cases c2 : ∃ x ∈ A, 145 ≤ x ∧ x ≤ 147
  · exact h2 A hA hM hs hsec c2
      (fun x hx h => by have := hthird x hx; have := n1 x hx; omega)
      hc hsq hsum htwo
  have n2 : ∀ x ∈ A, ¬ (145 ≤ x ∧ x ≤ 147) := fun x hx h => c2 ⟨x, hx, h⟩
  by_cases c3 : ∃ x ∈ A, 142 ≤ x ∧ x ≤ 144
  · exact h3 A hA hM hs hsec c3
      (fun x hx h => by have := hthird x hx; have := n1 x hx; have := n2 x hx; omega)
      hc hsq hsum htwo
  have n3 : ∀ x ∈ A, ¬ (142 ≤ x ∧ x ≤ 144) := fun x hx h => c3 ⟨x, hx, h⟩
  exact h4 A hA hM hs hsec
    (fun x hx h => by have := hthird x hx; have := n1 x hx; have := n2 x hx; have := n3 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
