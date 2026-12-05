import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1

/-! Split the case where every element other than 152 is at most 147: the second-largest is 147, 146, or at most 145. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H4_R1

open Finset

/-- The second-largest element is 147. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 147 ∈ A → (∀ x ∈ A, 147 < x → x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 146. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 146 ∈ A → (∀ x ∈ A, 146 < x → x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Every element other than 152 is at most 145. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → (∀ x ∈ A, 145 < x → x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 A hA h152 hsec hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 152 := fun x hx => (mem_Icc.mp (hA hx)).2
  by_cases c147 : 147 ∈ A
  · exact h1 A hA h152 c147 hsec hc hsq hsum htwo
  have n147 : ∀ x ∈ A, x ≠ 147 := fun x hx e => c147 (e ▸ hx)
  by_cases c146 : 146 ∈ A
  · exact h2 A hA h152 c146 (fun x hx h => by have := hsec x hx; have := n147 x hx; omega)
      hc hsq hsum htwo
  have n146 : ∀ x ∈ A, x ≠ 146 := fun x hx e => c146 (e ▸ hx)
  exact h3 A hA h152
    (fun x hx h => by have := hsec x hx; have := n147 x hx; have := n146 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H4_R1
