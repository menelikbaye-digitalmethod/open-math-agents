import OMAStatements.S_oeis_a240713

-- Reduction oeis-a240713.R1: finite range up to 300 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a240713_R1

open OMA.S_oeis_a240713

/-- Finite range (1 <= n <= 300). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 34, 76, 229} : Finset ℕ) → n ≤ 300 → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

/-- Open tail (beyond 300). -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p₁ p₂ p₃ p₄ : ℕ, IsGoldbachPair (2 * n) p₁ p₂ ∧ IsGoldbachPair (2 * n) p₃ p₄ ∧ (|(p₁ : ℤ) - p₃| = 6 ∨ |(p₁ : ℤ) - p₃| = 12)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240713.main := by
  intro h1 h2 n h1n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h1n hn h

end OMA.R_oeis_a240713_R1
