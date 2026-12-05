import Mathlib

/-!
# OEIS A401549

The sequence gives the order of the symmetry group of conjecturally optimal
coverings of the sphere by equal caps. The offset is 4, with a conjectured
continuation for n = 16..20 of 24, 4, 6, 2, 8.
-/

namespace OMA.S_oeis_a401549

def a (n : ℕ) : ℕ :=
  [24, 12, 48, 20, 8, 12, 16, 2, 120, 4, 24, 12, 24, 4, 6, 2, 8][n - 4]!

theorem main : ∀ n : ℕ, 4 ≤ n → a n = [24, 12, 48, 20, 8, 12, 16, 2, 120, 4, 24, 12, 24, 4, 6, 2, 8][n - 4]! := by
  sorry

end OMA.S_oeis_a401549
