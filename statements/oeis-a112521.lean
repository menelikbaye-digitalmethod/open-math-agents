import Mathlib

/-!
# OEIS A112521: Sequence related to NOR bracketings

Source: https://oeis.org/A112521
Credit: Sudharsan Rajendiran

A112521 (offset 0) is given by `a(n) = Sum_{j=0..n-1} (-1)^j * C(2j, j) * C(2n-j-2, n-j-1)`
(the Mathematica program of the entry; `a(0) = 0`), with data 0, 1, 0, 6, 4, 60, 84, 700, ...
Gerald McGarvey conjectured (Oct 2008): starting with `n = 1`, `a(n)` is the main diagonal of the
array defined by `T(1,1) = 1`, `T(i,j) = 0` if `i < 1` or `j < 1`, and
`T(n,k) = T(n,k-2) + T(n,k-1) - 2*T(n-1,k-1) + T(n-1,k) + T(n-2,k)` otherwise.
We state `a(n) = T(n,n)` for all `n ≥ 1`.

Conventions: the array is `T : ℕ → ℕ → ℤ` with `T 0 k = T n 0 = 0`; the recurrence is written out
by cases, dropping the terms whose indices would be below 1 (they vanish): for `n = 1` only
`T(1,k-2) + T(1,k-1)` remain, and for `k = 1` only `T(n-1,1) + T(n-2,1)` remain.
In `a`, the natural subtraction `2n-j-2`, `n-j-1` is exact since `j ≤ n-1`.
-/

namespace OMA.S_oeis_a112521

/-- A112521(n) = Sum_{j=0..n-1} (-1)^j * C(2j, j) * C(2n-j-2, n-j-1). -/
def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (-1) ^ j * ((Nat.choose (2 * j) j : ℤ) *
    (Nat.choose (2 * n - j - 2) (n - j - 1) : ℤ))

/-- McGarvey's array: `T(1,1) = 1`, zero outside `i, j ≥ 1`, and
`T(n,k) = T(n,k-2) + T(n,k-1) - 2*T(n-1,k-1) + T(n-1,k) + T(n-2,k)` otherwise. -/
def T : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _, 0 => 0
  | 1, 1 => 1
  | 1, k + 2 => T 1 k + T 1 (k + 1)
  | n + 2, 1 => T (n + 1) 1 + T n 1
  | n + 2, k + 2 => T (n + 2) k + T (n + 2) (k + 1) - 2 * T (n + 1) (k + 1) +
      T (n + 1) (k + 2) + T n (k + 2)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = T n n := by
  sorry

end OMA.S_oeis_a112521
