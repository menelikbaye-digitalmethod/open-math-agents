import OMAReductions.R_Erdos402_erdos_402_R1
import Mathlib

-- Reduction of Erdos402.erdos_402.R1.H2
-- Credit: @vantawhiteout
-- Splits on whether the witness pair has a = b or a != b.

namespace OMA.R_Erdos402_erdos_402_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, (a.gcd a : ℚ) ≤ (a / A.card : ℚ)

def H2 : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R1.H2 := by
  intro h1 h2 A h0 hne hgcd hsmall
  by_cases h : ∃ a ∈ A, (a.gcd a : ℚ) ≤ (a / A.card : ℚ)
  · obtain ⟨a, ha, hle⟩ := h1 A h0 hne hgcd hsmall
    exact ⟨a, ha, a, ha, hle⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := h2 A h0 hne hgcd hsmall
    exact ⟨a, ha, b, hb, hab.2⟩

end OMA.R_Erdos402_erdos_402_R1_H2_R1
