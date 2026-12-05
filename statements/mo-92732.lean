import Mathlib

/-! Source: https://mathoverflow.net/questions/92732 -/

namespace OMA.S_mo_92732

open Matrix

def exceptional {n : ℕ} (a b i j : Fin n) : Prop :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a)

/-- A sufficient condition for a positive dominant eigenvector. For a matrix
with positive constant row sum, a sufficiently small negative pair is allowed. -/
theorem main : ∀ (n : ℕ) (a b c : Fin n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α M β r : ℝ), a ≠ b → c ≠ a → c ≠ b → A.IsSymm →
    0 < α → 0 < β → 0 < r → 2 * β * M < α ^ 2 →
    (∀ i j, exceptional a b i j → A i j = -β) →
    (∀ i j, ¬ exceptional a b i j → α ≤ A i j ∧ A i j ≤ M) →
    (∀ i, ∑ j, A i j = r) →
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v ∧
      ∀ μ ∈ spectrum ℝ A, |μ| ≤ r := by sorry

end OMA.S_mo_92732
