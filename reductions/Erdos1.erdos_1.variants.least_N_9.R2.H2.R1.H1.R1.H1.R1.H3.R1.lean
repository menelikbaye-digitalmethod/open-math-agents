import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1

/-! Split the second-largest-149-or-148 case: second 149 with third 146..148 or at most 145, and second 148 with third 145..147 or at most 144. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H3_R1

open Finset

/-- The second-largest element is 149 and the third-largest lies in [146, 148]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 149 ∈ A → (∀ x ∈ A, 149 < x → x = 152) →
    (∃ x ∈ A, 146 ≤ x ∧ x ≤ 148) →
    (∀ x ∈ A, 148 < x → x = 152 ∨ x = 149) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 149 and the third-largest is at most 145. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 149 ∈ A → (∀ x ∈ A, 149 < x → x = 152) →
    (∀ x ∈ A, 145 < x → x = 152 ∨ x = 149) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 148 and the third-largest lies in [145, 147]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 148 ∈ A → (∀ x ∈ A, 148 < x → x = 152) →
    (∃ x ∈ A, 145 ≤ x ∧ x ≤ 147) →
    (∀ x ∈ A, 147 < x → x = 152 ∨ x = 148) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 148 and the third-largest is at most 144. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 148 ∈ A → (∀ x ∈ A, 148 < x → x = 152) →
    (∀ x ∈ A, 144 < x → x = 152 ∨ x = 148) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 A hA h152 hex hsec hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 152 := fun x hx => (mem_Icc.mp (hA hx)).2
  by_cases c149 : 149 ∈ A
  · have hsec' : ∀ x ∈ A, 149 < x → x = 152 := hsec
    by_cases c1 : ∃ x ∈ A, 146 ≤ x ∧ x ≤ 148
    · exact h1 A hA h152 c149 hsec' c1
        (fun x hx h => by have := hle x hx; have := hsec x hx; omega) hc hsq hsum htwo
    have n1 : ∀ x ∈ A, ¬ (146 ≤ x ∧ x ≤ 148) := fun x hx h => c1 ⟨x, hx, h⟩
    exact h2 A hA h152 c149 hsec'
      (fun x hx h => by have := hle x hx; have := hsec x hx; have := n1 x hx; omega) hc hsq hsum htwo
  have n149 : ∀ x ∈ A, x ≠ 149 := fun x hx e => c149 (e ▸ hx)
  have c148 : 148 ∈ A := by
    obtain ⟨x, hx, h1, h2⟩ := hex
    have := n149 x hx
    have e : x = 148 := by omega
    exact e ▸ hx
  have hsec' : ∀ x ∈ A, 148 < x → x = 152 := fun x hx h => by
    have := hsec x hx; have := n149 x hx; omega
  by_cases c1 : ∃ x ∈ A, 145 ≤ x ∧ x ≤ 147
  · exact h3 A hA h152 c148 hsec' c1
      (fun x hx h => by have := hle x hx; have := hsec' x hx; omega) hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (145 ≤ x ∧ x ≤ 147) := fun x hx h => c1 ⟨x, hx, h⟩
  exact h4 A hA h152 c148 hsec'
    (fun x hx h => by have := hle x hx; have := hsec' x hx; have := n1 x hx; omega) hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1_H3_R1
