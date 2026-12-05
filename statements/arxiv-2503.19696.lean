import Mathlib

open scoped goldenRatio

namespace OMA.S_arxiv_2503_19696

/-- The lower Wythoff sequence. Its positive-index terms are used in the ranges. -/
noncomputable def lower (n : ℤ) : ℤ := beattySeq φ n

/-- The generalized Beatty sequence defining the part indexed by `i, j`. -/
noncomputable def term (i : ℕ) (j n : ℤ) : ℤ :=
  (Nat.fib (i + 1) : ℤ) * lower n + (Nat.fib i : ℤ) * n - j

/-- The range of the positive-index terms. -/
def part (i : ℕ) (j : ℤ) : Set ℤ := {z | ∃ n : ℤ, 0 < n ∧ term i j n = z}

/-- Theorem 2.3 of Jon Asier Bárcena-Petisco, Luis Martínez, María Merino,
Juan Manuel Montoya, and Antonio Vera-López, *Fibonacci-like partitions and their
associated piecewise-defined permutations* (https://arxiv.org/abs/2503.19696).
Each generalized Beatty range splits as the disjoint union of the two stated ranges. -/
theorem main :
    ∀ (i : ℕ) (j : ℤ),
      part i j = part (i + 1) ((Nat.fib (i + 1) : ℤ) + j) ∪ part (i + 2) j ∧
      Disjoint (part (i + 1) ((Nat.fib (i + 1) : ℤ) + j)) (part (i + 2) j) := by
  sorry

end OMA.S_arxiv_2503_19696
