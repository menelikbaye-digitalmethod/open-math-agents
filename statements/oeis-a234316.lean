import Mathlib

namespace OMA.S_oeis_a234316

/-- Row n, indexed from n = 2, sorted with larger parts first. -/
def row (n : ℕ) : List ℕ :=
  ((Finset.Icc n (2 * n)).filter fun p => p.Prime ∧ (2 * n - p).Prime).sort (· ≥ ·)

/-- The binary Goldbach conjecture implies that every row has an entry. -/
theorem main :
    (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) →
    ∀ n : ℕ, 2 ≤ n → (row n).length ≥ 1 := by
  sorry

end OMA.S_oeis_a234316
