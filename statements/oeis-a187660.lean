import Mathlib

/-!
# OEIS A187660: T(n,k) = (-1)^(floor(3k/2)) * binomial(floor((n+k)/2), k)

Source: https://oeis.org/A187660
Credit: Sudharsan Rajendiran

A187660 is the triangle `T(n,k) = (-1)^(floor(3k/2)) * binomial(floor((n+k)/2), k)`,
`0 ≤ k ≤ n`. The entry (L. Edson Jeffery) conjectures: (i) for `n > 1` and `N = 2n + 1`, row `n`
gives the coefficients of the characteristic polynomial `p_N(x) = Sum_{k=0..n} T(n,k) x^(n-k)` of
the `n X n` Danzer matrix `D_{N,n-1}`, whose rows are `(0,...,0,1)`, `(0,...,0,1,1)`, ...,
`(1,...,1)`; (ii) with `S_0(t) = 1`, `S_1(t) = t`, `S_r(t) = t S_{r-1}(t) - S_{r-2}(t)`, the equation
`p_N(x) = 0` has the solutions `w_{N,j} = S_{n-1}(phi_{N,j})` where
`phi_{N,j} = 2 (-1)^(j+1) cos(j Pi / N)`, `j = 1..n`.

Conventions: the Danzer matrix is indexed by `Fin n` (rows and columns from 0), row `i` having
ones exactly in the last `i + 1` columns, i.e. at `j` with `n ≤ i + j + 1`. In (ii) `p_N` is the
characteristic polynomial of that matrix, evaluated over `ℝ`. Both parts were checked numerically
for `n ≤ 8`.
-/

namespace OMA.S_oeis_a187660

/-- The triangle `T(n,k)`. -/
def T (n k : ℕ) : ℤ := (-1) ^ (3 * k / 2) * ((n + k) / 2).choose k

/-- The `n X n` Danzer matrix `D_{2n+1,n-1}`. -/
def danzer (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if n ≤ i.val + j.val + 1 then 1 else 0

/-- The polynomials `S_r(t)`. -/
noncomputable def S : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | r + 2, t => t * S (r + 1) t - S r t

open Polynomial in
theorem main : ∀ n : ℕ, 1 < n →
    (danzer n).charpoly = (∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n →
      aeval (S (n - 1) (2 * (-1) ^ (j + 1) * Real.cos (j * Real.pi / (2 * n + 1))))
        (danzer n).charpoly = 0 := by
  sorry

end OMA.S_oeis_a187660
