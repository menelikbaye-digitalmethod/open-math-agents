import Mathlib

/-!
# OEIS A193138

For `n ≥ 3`, the sequence is conjectured to count primitive representations
`n = x² + y²` by nonzero, distinct squares, with order and signs ignored.
Equivalently, it is the number of coprime pairs `0 < x < y` with `x² + y² = n`.
-/

namespace OMA.S_oeis_a193138

/-- Number of coprime pairs `0 < x < y` whose squares sum to `n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 n |>.product (Finset.Icc 1 n) |>.filter fun p =>
    p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2).card

theorem main : ∀ n : ℕ, 3 ≤ n →
    a n =
      (Finset.Icc 1 n |>.product (Finset.Icc 1 n) |>.filter fun p =>
        p.1 < p.2 ∧ p.1 * p.1 + p.2 * p.2 = n ∧ Nat.Coprime p.1 p.2).card := by
  sorry

end OMA.S_oeis_a193138
