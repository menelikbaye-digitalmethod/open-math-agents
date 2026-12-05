import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1

/-! Split the maximum-152 case by the second-largest element: it is 151, 150, 149 or 148,
or at most 147. Each case is the original statement with that extra hypothesis, so each one
can be checked by a separate, smaller rejection search (the subset lower bounds for maximum
152 put the second-largest element at 145 or above). -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1

open Finset

/-- The second-largest element is 151. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 151 ∈ A → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 150. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → 150 ∈ A → (∀ x ∈ A, 150 < x → x = 152) →
    A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 149 or 148. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → (∃ x ∈ A, 148 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Every element other than 152 is at most 147. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 152 → 152 ∈ A → (∀ x ∈ A, 147 < x → x = 152) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 A hA h152 hc hsq hsum htwo
  have hle : ∀ x ∈ A, x ≤ 152 := fun x hx => (mem_Icc.mp (hA hx)).2
  by_cases c151 : 151 ∈ A
  · exact h1 A hA h152 c151 hc hsq hsum htwo
  have n151 : ∀ x ∈ A, x ≠ 151 := fun x hx e => c151 (e ▸ hx)
  by_cases c150 : 150 ∈ A
  · exact h2 A hA h152 c150 (fun x hx h => by have := hle x hx; have := n151 x hx; omega)
      hc hsq hsum htwo
  have n150 : ∀ x ∈ A, x ≠ 150 := fun x hx e => c150 (e ▸ hx)
  by_cases c148 : ∃ x ∈ A, 148 ≤ x ∧ x ≤ 149
  · exact h3 A hA h152 c148
      (fun x hx h => by have := hle x hx; have := n151 x hx; have := n150 x hx; omega)
      hc hsq hsum htwo
  have n148 : ∀ x ∈ A, ¬ (148 ≤ x ∧ x ≤ 149) := fun x hx h => c148 ⟨x, hx, h⟩
  exact h4 A hA h152
    (fun x hx h => by
      have := hle x hx; have := n151 x hx; have := n150 x hx; have := n148 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H1_R1
