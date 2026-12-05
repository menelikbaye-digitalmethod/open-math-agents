import Mathlib

/-!
# OEIS A305709: least k with n < b < k and n b k a square, compared with A072905

Source: https://oeis.org/A305709
Credit: Sudharsan Rajendiran

A305709(n) (offset 1) is the least `k` such that there exists a three-term sequence
`n = b_1 < b_2 < b_3 = k` with `b_1 b_2 b_3` a square. A072905(n) is the least `k > n` such that
`k n` is a square. Peter Kagey conjectured (Jun 2018) that `a(n) < A072905(n)` with finitely many
nonsquare exceptions, i.e. the set of nonsquare `n ≥ 1` with `a(n) ≥ A072905(n)` is finite (the
exceptions found below 1500 are `8` and `392`).

Conventions: both sequences are defined with `sInf` of the corresponding sets of `k`; the sets
are nonempty for `n ≥ 1` (for A305709 take `b = 2n`, `k = 2n^2` when `n ≥ 2`, and `1 · 2 · 8` for
`n = 1`; for A072905 take `k = 4n`).
-/

namespace OMA.S_oeis_a305709

/-- A305709(n): the least `k` with some `b`, `n < b < k`, such that `n * b * k` is a square. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | ∃ b : ℕ, n < b ∧ b < k ∧ IsSquare (n * b * k)}

/-- A072905(n): the least `k > n` such that `k * n` is a square. -/
noncomputable def A072905 (n : ℕ) : ℕ := sInf {k : ℕ | n < k ∧ IsSquare (k * n)}

theorem main : Set.Finite {n : ℕ | 1 ≤ n ∧ ¬ IsSquare n ∧ A072905 n ≤ a n} := by
  sorry

end OMA.S_oeis_a305709
