import Mathlib

/-!
# OEIS A228379: det[(i^2+j^2)^n]_{i,j=0..n-1}

Source: https://oeis.org/A228379
Credit: Sudharsan Rajendiran

A228379(n) (offset 1) is the determinant of the `n X n` matrix with `(i,j)`-entry
`(i^2 + j^2)^n` for `i, j = 0, ..., n-1`. Zhi-Wei Sun conjectured (Aug 2013) that for `n > 2`,
`(-1)^(n(n-1)/2) a(n) > 0` and `2 Product_{k=1..n} (k! (2k-1)!)` divides `a(n)`; and that if
`b(n)` denotes the `n X n` determinant with `(i,j)`-entry `(i+j)^n`, then
`b(n) (-1)^(n(n-1)/2) / ((n-2)! n Product_{k=1..n} k!)` is a positive integer for any `n > 2`.
We state all three claims for `n > 2` (the last as positivity of `(-1)^(n(n-1)/2) b(n)` together
with divisibility).

Conventions: matrices are over `ℤ`, indexed by `Fin n` with index `i` standing for `i`.
-/

namespace OMA.S_oeis_a228379

/-- A228379(n) = det[(i^2+j^2)^n]_{i,j=0..n-1}. -/
def a (n : ℕ) : ℤ := (Matrix.of fun i j : Fin n => ((i : ℤ) ^ 2 + (j : ℤ) ^ 2) ^ n).det

/-- `b(n) = det[(i+j)^n]_{i,j=0..n-1}`. -/
def b (n : ℕ) : ℤ := (Matrix.of fun i j : Fin n => ((i : ℤ) + (j : ℤ)) ^ n).det

theorem main : ∀ n : ℕ, 2 < n →
    0 < (-1 : ℤ) ^ (n * (n - 1) / 2) * a n ∧
      (2 * ∏ k ∈ Finset.Icc 1 n, ((k.factorial : ℤ) * ((2 * k - 1).factorial : ℤ))) ∣ a n ∧
      0 < (-1 : ℤ) ^ (n * (n - 1) / 2) * b n ∧
      (((n - 2).factorial : ℤ) * n * ∏ k ∈ Finset.Icc 1 n, (k.factorial : ℤ)) ∣ b n := by
  sorry

end OMA.S_oeis_a228379
