import Mathlib

/-!
# A267192: Mathar's recurrence for column 3 of the Pascal rhombus

Source: https://oeis.org/A267192 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A059317 (Pascal's rhombus) is the triangle `T(n,k)`, `n ≥ 0`, `0 ≤ k ≤ 2n`, in which each entry is
the sum of the 3 terms above it in the previous row and the one term above it two rows back:
`T(0,0) = 1`, `T(1,0) = T(1,1) = T(1,2) = 1` and
`T(n,k) = T(n-1,k) + T(n-1,k-1) + T(n-1,k-2) + T(n-2,k-2)` for `n ≥ 2` (terms with a negative
index or with `k > 2n` are `0`). Rows: `1; 1, 1, 1; 1, 2, 4, 2, 1; 1, 3, 8, 9, 8, 3, 1; ...`.

A267192 is column 3 of the rhombus displayed as an isosceles triangle, i.e. the entries
`T(n, n+3)` three places right of the centre `T(n,n)` (equivalently `T(n, n-3)` by symmetry).
Offset `0`, data `0, 0, 0, 1, 4, 19, 70, 261, 914, 3177, 10816, 36566, 122552, ...`.

Conjecture (R. J. Mathar, Jul 23 2017):
`(n-2)(n-3)(n+3) a(n) - n(2n-1)(n-2) a(n-1) - (n-1)(5n^2-10n+18) a(n-2)
  + n(2n-3)(n-2) a(n-3) + n(n+1)(n-5) a(n-4) = 0` (stated for `n ≥ 4`).
-/

namespace OMA.S_oeis_a267192

/-- Pascal's rhombus A059317 as a function on all `k` (zero outside `0 ≤ k ≤ 2n`). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 2 then 1 else 0
  | n + 2, k => T (n + 1) k + (if 1 ≤ k then T (n + 1) (k - 1) else 0) +
      (if 2 ≤ k then T (n + 1) (k - 2) else 0) + (if 2 ≤ k then T n (k - 2) else 0)

/-- Column 3 of the centred rhombus. -/
def a (n : ℕ) : ℕ := T n (n + 3)

/-- Mathar's conjectured holonomic recurrence. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) + 3) * (a n : ℤ)
      - (n : ℤ) * (2 * (n : ℤ) - 1) * ((n : ℤ) - 2) * (a (n - 1) : ℤ)
      - ((n : ℤ) - 1) * (5 * (n : ℤ) ^ 2 - 10 * (n : ℤ) + 18) * (a (n - 2) : ℤ)
      + (n : ℤ) * (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) * (a (n - 3) : ℤ)
      + (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) - 5) * (a (n - 4) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a267192
