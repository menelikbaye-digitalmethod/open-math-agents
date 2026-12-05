import Mathlib

namespace OMA.S_mo_14189

/-- Constants in Gamma Factors in Functional Equations for Zeta Functions.
Source: https://mathoverflow.net/questions/14189
Rescaling the local factors of three archimedean types by fixed nonzero
constants preserves, and reflects, the completed reflection equation,
regardless of the multiplicities of those types and the other factors.
-/
theorem main :
  ∀ (f g₁ g₂ g₃ : ℂ → ℂ) (n₁ n₂ n₃ : ℕ)
    (c₁ c₂ c₃ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
    ((∀ s : ℂ,
      f s * (c₁ * g₁ s)^n₁ * (c₂ * g₂ s)^n₂ * (c₃ * g₃ s)^n₃ =
      f (1-s) * (c₁ * g₁ (1-s))^n₁ * (c₂ * g₂ (1-s))^n₂ * (c₃ * g₃ (1-s))^n₃) ↔
     (∀ s : ℂ,
      f s * (g₁ s)^n₁ * (g₂ s)^n₂ * (g₃ s)^n₃ =
      f (1-s) * (g₁ (1-s))^n₁ * (g₂ (1-s))^n₂ * (g₃ (1-s))^n₃)) := by sorry

end OMA.S_mo_14189
