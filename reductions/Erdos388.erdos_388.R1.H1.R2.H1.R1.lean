import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2

/-!
# Reduction Erdos388.erdos_388.R1.H1.R2.H1.R1: equal vs proper-multiple lengths

The parent asks for finiteness of equal-product disjoint blocks whenever `k₂ ∣ k₁`
(with `k₁, k₂ > 3`). That divisible-length family splits into the equal-length
case `k₁ = k₂` (H1) and the proper-multiple case `2 * k₂ ≤ k₁` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1

/-- Equal-length divisible case: `k₁ = k₂ > 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 < k →
    {p : ℕ × ℕ | p.1 + k ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k, (p.2 + j)}.Finite

/-- Proper-multiple divisible case: `k₂ ∣ k₁` and `k₁ ≥ 2 * k₂`. -/
def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → k₂ ∣ k₁ → 2 * k₂ ≤ k₁ →
    {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
      ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R2.H1 := by
  intro heq hmult k₁ k₂ hk₁ hk₂ hdvd
  rcases eq_or_ne k₁ k₂ with heq12 | hne
  · rw [heq12]
    exact heq k₂ hk₂
  · obtain ⟨d, hd⟩ := hdvd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
      omega
    have hd1 : d ≠ 1 := by
      rintro rfl
      simp [hd] at hne
    have hd2 : 2 ≤ d := by omega
    have : 2 * k₂ ≤ k₁ := by
      calc 2 * k₂ ≤ d * k₂ := Nat.mul_le_mul_right k₂ hd2
        _ = k₁ := by rw [hd, mul_comm]
    exact hmult k₁ k₂ hk₁ hk₂ ⟨d, hd⟩ this

end OMA.R_Erdos388_erdos_388_R1_H1_R2_H1_R1
