import Mathlib

namespace OMA.S_oeis_a335139

/-- The nth prime, with the prime indices starting at 1. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The first two terms are given in the entry. Thereafter choose a prime
at least as large as the preceding term and at minimum distance from
half of the corresponding prime. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | n + 3 =>
    Classical.epsilon fun q : ℕ =>
      q.Prime ∧ a (n + 2) ≤ q ∧
      ∀ r : ℕ, r.Prime → a (n + 2) ≤ r →
        ((2 * (q : ℤ) - p (n + 4))).natAbs ≤ (2 * (r : ℤ) - p (n + 4)).natAbs

/-- Signed offsets, and their partial sums through index n. -/
noncomputable def partialSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (2 * (a (i + 1) : ℤ) - p (i + 2))

/-- The signed-offset partial sums change sign infinitely often and
have absolute value strictly below the square root of their index. -/
theorem main :
    (∀ N : ℕ, ∃ n ≥ N, 0 < partialSum n) ∧
    (∀ N : ℕ, ∃ n ≥ N, partialSum n < 0) ∧
    (∀ n : ℕ, 0 < n → |(partialSum n : ℝ)| < Real.sqrt n) := by
  sorry

end OMA.S_oeis_a335139
