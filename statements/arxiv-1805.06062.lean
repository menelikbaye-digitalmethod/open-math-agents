import Mathlib.Tactic

namespace OMA.S_arxiv_1805_06062

-- Lemma 4.4. Transfer an intersection determinant bound between two slopes.
theorem main : ∀ (n₁ d₁ n₂ d₂ p q : ℚ), 0 < d₁ → 0 < d₂ → 0 < q →
    |n₂ * q - d₂ * p| ≤
        (q / d₁) * |n₂ * d₁ - n₁ * d₂| + (d₂ / d₁) * |n₁ * q - d₁ * p| ∧
      (|n₂ * d₁ - n₁ * d₂| = 1 → |n₁ * q - d₁ * p| ≤ d₁ → q ≤ d₁ →
        |n₂ * q - d₂ * p| ≤ 1 + d₂) := by
  sorry

end OMA.S_arxiv_1805_06062
