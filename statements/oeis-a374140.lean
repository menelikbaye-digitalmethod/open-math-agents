import Mathlib

/-!
# OEIS A374140: permanent of the symmetric Toeplitz matrix with entries abs(i-j), 1 on the diagonal

Source: https://oeis.org/A374140
Credit: Sudharsan Rajendiran

A374140(n) is the permanent of the `n × n` symmetric Toeplitz matrix whose entry `(i, j)` is
`|i - j|` for `i ≠ j` and `1` for `i = j` (offset 0, with `a(0) = 1`, the permanent of the empty matrix).
Stefano Spezia conjectured (Jul 05 2024) that `a(n)` is the minimal permanent of an `n × n`
symmetric Toeplitz matrix having `1` on the main diagonal and all the integers `1, 2, ..., n-1`
off the diagonal.

Conventions: a symmetric Toeplitz matrix with `1` on the diagonal is determined by the values
`t 1, ..., t (n-1)` on its off-diagonals: entry `(i, j)` is `t |i - j|` for `i ≠ j`. Using all the
integers `1, ..., n-1` off the diagonal means `t` maps `{1, ..., n-1}` bijectively onto itself
(each off-diagonal carries a distinct value). Since the case `t = id` is `a(n)` itself, the
conjecture is stated as `a n ≤` the permanent for every such `t`.
-/

namespace OMA.S_oeis_a374140

/-- The `n × n` symmetric Toeplitz matrix with `1` on the diagonal and `t |i - j|` off it. -/
def toep (n : ℕ) (t : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i = j then 1 else t (Nat.dist i.val j.val)

/-- A374140(n): the permanent of the matrix with entries `|i - j|` off the diagonal and `1` on it. -/
def a (n : ℕ) : ℕ := (toep n id).permanent

theorem main : ∀ n : ℕ, ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) → a n ≤ (toep n t).permanent := by
  sorry

end OMA.S_oeis_a374140
