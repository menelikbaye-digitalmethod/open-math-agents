import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the case (second-largest 151, third-largest at most 147) of maximum 153 by the
third-largest element: 144..147, or at most 143. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- The second-largest element is 151 and the third-largest lies in [144, 147]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 151 ∈ A → (∀ x ∈ A, 151 < x → x = 153) →
    (∃ x ∈ A, 144 ≤ x ∧ x ≤ 147) →
    (∀ x ∈ A, 147 < x → x = 153 ∨ x = 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element is 151 and the third-largest is at most 143. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → 151 ∈ A → (∀ x ∈ A, 151 < x → x = 153) →
    (∀ x ∈ A, 143 < x → x = 153 ∨ x = 151) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A hA hM hs hsec hthird hc hsq hsum htwo
  by_cases c1 : ∃ x ∈ A, 144 ≤ x ∧ x ≤ 147
  · exact h1 A hA hM hs hsec c1 hthird hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (144 ≤ x ∧ x ≤ 147) := fun x hx h => c1 ⟨x, hx, h⟩
  exact h2 A hA hM hs hsec
    (fun x hx h => by
      rcases Nat.lt_or_ge 147 x with h' | h'
      · exact hthird x hx h'
      · exact (n1 x hx ⟨by omega, h'⟩).elim)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
