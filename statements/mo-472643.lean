import Mathlib

namespace OMA.S_mo_472643

def freyCurve (a b : ℤ) (p : ℕ) : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := b ^ p - a ^ p
  a₃ := 0
  a₄ := -(a ^ p * b ^ p)
  a₆ := 0

theorem main :
    ∀ (a b c : ℤ) (p ℓ : ℕ),
      Nat.Prime p → 5 ≤ p → Nat.Prime ℓ → ℓ ≠ 2 →
      IsCoprime a b ∧ IsCoprime a c ∧ IsCoprime b c →
      a ^ p + b ^ p + c ^ p = 0 →
      (¬ (ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (freyCurve a b p).Δ) ∧
      ((ℓ : ℤ) ∣ a * b * c → ¬ (ℓ : ℤ) ∣ (freyCurve a b p).c₄) := by
  sorry

end OMA.S_mo_472643
