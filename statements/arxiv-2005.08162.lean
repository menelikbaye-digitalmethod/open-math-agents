import Mathlib.Tactic

namespace OMA.S_arxiv_2005_08162

-- The numerator closure bracket from Section 8 in the two skein coordinates.
def closureBracket {K : Type*} [Field K] (δ : K) (t x : K × K) : K :=
  (t.1 * δ + t.2) * x.1 + (t.1 + t.2 * δ) * x.2

-- Theorem 21 in bracket coordinates, with the two Cramer formulas in its proof.
-- Distinct Conway fractions supply the nonzero determinant of the tangle rows.
theorem main : ∀ {K : Type*} [Field K] (δ : K) (t₁ t₂ : K × K) (l₁ l₂ : K),
    δ ^ 2 ≠ 1 → t₁.1 * t₂.2 - t₁.2 * t₂.1 ≠ 0 →
    let det := (δ ^ 2 - 1) * (t₁.1 * t₂.2 - t₁.2 * t₂.1)
    ∀ x : K × K, (closureBracket δ t₁ x = l₁ ∧ closureBracket δ t₂ x = l₂) ↔
      x = ((l₁ * (t₂.1 + t₂.2 * δ) - (t₁.1 + t₁.2 * δ) * l₂) / det,
        ((t₁.1 * δ + t₁.2) * l₂ - l₁ * (t₂.1 * δ + t₂.2)) / det) := by
  sorry

end OMA.S_arxiv_2005_08162
