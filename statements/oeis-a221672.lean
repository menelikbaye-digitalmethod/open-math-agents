import Mathlib

/-!
# OEIS A221672: Length of shortest non-constant arithmetic progression containing n squares

Source: https://oeis.org/A221672
Credit: Sudharsan Rajendiran

A221672(n) (offset 1) is the length of the shortest non-constant arithmetic progression (AP)
containing `n` squares (data: 1, 2, 3, 5, 8, 13, 16, 23, 27, 36, 41, 52). González-Jiménez and
Xarles (2013) conjecture that for `n ≥ 5` the sequence `a(n) - 1` equals the tail
7, 12, 15, 22, 26, 35, 40, 51, ... of A001318 (generalized pentagonal numbers `k(3k-1)/2` for
`k = 0, ±1, ±2, ...`); they prove it up to `a(12) - 1 = 51`.

Conventions: an AP of length `L` is `a, a + d, ..., a + (L-1)d` with `a, d ∈ ℤ`, `d ≠ 0` (an AP of
rationals can be scaled by a square to one of integers without changing the count); a square is
`r^2` with `r ∈ ℤ`. `numSq a d L` counts the indices `k < L` with `a + k d` a square (the terms are
distinct since `d ≠ 0`), and `A n` is the least `L` such that some AP of length `L` contains at
least `n` squares. The generalized pentagonal numbers in increasing order are
`G 0 = 0, G 1 = 1, G 2 = 2, G 3 = 5, G 4 = 7, ...`: `G (2k - 1) = k(3k-1)/2`, `G (2k) = k(3k+1)/2`;
the tail starting at 7 is `G (n - 1)` for `n ≥ 5`, so the conjecture reads `A n = G (n - 1) + 1`.
-/

namespace OMA.S_oeis_a221672

/-- The number of squares among `a, a + d, ..., a + (L-1) d`. -/
noncomputable def numSq (a d : ℤ) (L : ℕ) : ℕ :=
  Set.ncard {k : ℕ | k < L ∧ ∃ r : ℤ, a + k * d = r ^ 2}

/-- A221672(n): the shortest length of a non-constant AP containing at least `n` squares. -/
noncomputable def A (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∃ a d : ℤ, d ≠ 0 ∧ n ≤ numSq a d L}

/-- The generalized pentagonal numbers (A001318) in increasing order. -/
def G (i : ℕ) : ℕ :=
  if i % 2 = 1 then ((i + 1) / 2) * (3 * ((i + 1) / 2) - 1) / 2
  else (i / 2) * (3 * (i / 2) + 1) / 2

theorem main : ∀ n : ℕ, 5 ≤ n → A n = G (n - 1) + 1 := by
  sorry

end OMA.S_oeis_a221672
