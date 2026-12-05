import Mathlib

/-!
# Row polynomials of OEIS A259569 (face numbers of the convex hull of the permutations of (0,1,...,1,2))

Source: https://oeis.org/A259569
Credit: @kristianstoyl

A259569: "Triangle T(n,k) read by rows, where T(n,k) is the number of k-dimensional faces of the
polytope that is the convex hull of all permutations of the list (0,1,...,1,2), where there are
n - 1 ones, for n > 0. T(0,0) is 1." Rows: 1; 2, 1; 6, 6, 1; 12, 24, 14, 1; 20, 60, 70, 30, 1; ...

The conjecture (Kevin J. Gomez, Jul 25 2017):
"Conjecture: Sum_{k=0..n-1} T(n,k)*x^(n-k-1) = x^(n+1) - 2(x+1)^(n+1) + (x+2)^(n+1)."

Definition used. The geometric definition (face counts of a polytope) is not formalised here.
`T` is defined by the formulas that the entry has listed since before the conjecture was made:
"T(n,n) = 1, n >= 0.", "T(n,n-1) = 2^(n+1)-2, n > 0." and
"T(n,k) = (n+1)*T(n-1,k)/(n-k-1), 0 <= k < n-1, n >= 2."
These three rules determine the whole triangle (the division is exact; `T n k = 0` for `k > n`
is a convention that is never used). The closed formula added to the entry in 2024,
`T(n,k) = binomial(n+1,k+2)*(4*2^k - 2)`, is NOT used in the definition.
Check (`#eval`): the definition reproduces all 66 terms of the DATA section (rows 0 to 10), and
agrees with the entry's further formula `T(n,0) = n(n+1)` for `1 ≤ n ≤ 30`.

Reading.
* `x` is an indeterminate: the identity is stated in the polynomial ring `ℤ[X]`.
* The conjecture is for the rows `n ≥ 1` (the sum runs over `k = 0..n-1`). It is stated for all
  `n : ℕ`; for `n = 0` the sum is empty and the right-hand side is `x - 2(x+1) + (x+2) = 0`.
* For `k < n` the exponent `n - k - 1` is an ordinary (non-truncated) subtraction.
-/

namespace OMA.S_oeis_a259569

open Polynomial

/-- The triangle A259569, by the formulas of the entry: `T(n,n) = 1`,
`T(n,n-1) = 2^(n+1) - 2` for `n > 0`, and `T(n,k) = (n+1)*T(n-1,k)/(n-k-1)` for `k < n-1`
(written here with `n + 1` in place of `n`). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
    if k = n + 1 then 1
    else if k = n then 2 ^ (n + 2) - 2
    else if k < n then (n + 2) * T n k / (n - k)
    else 0

/-- Gomez's conjectured row-polynomial identity. -/
theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, C ((T n k : ℕ) : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  sorry

end OMA.S_oeis_a259569
