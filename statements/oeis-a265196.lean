import Mathlib

/-!
# OEIS A265196: coefficients of Borwein's polynomials

Source: https://oeis.org/A265196
Credit: Sudharsan Rajendiran

A265196 is the irregular triangle (rows `n ≥ 0`) with `T(n,k)` the coefficient of `x^k` in
`Product_{j=0..n} (1 - x^(3j+1)) (1 - x^(3j+2))`. The entry records the (first) Borwein
conjecture: `T(n,k) ≥ 0` when `k` is a multiple of `3`, and `T(n,k) ≤ 0` when `k` is not a
multiple of `3`. We state it for all `n` and all `k` (coefficients beyond the degree are `0`, so
this is the same as the statement for the row entries).

Conventions: the product is a polynomial over `ℤ`, and `T n k` is `Polynomial.coeff`.
-/

namespace OMA.S_oeis_a265196

/-- The `n`-th Borwein polynomial `Product_{j=0..n} (1 - x^(3j+1)) (1 - x^(3j+2))` over `ℤ`. -/
noncomputable def P (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range (n + 1),
    (1 - Polynomial.X ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))

/-- A265196 `T(n,k)`: the coefficient of `x^k` in `P n`. -/
noncomputable def T (n k : ℕ) : ℤ := (P n).coeff k

theorem main : ∀ n k : ℕ, (3 ∣ k → 0 ≤ T n k) ∧ (¬ 3 ∣ k → T n k ≤ 0) := by
  sorry

end OMA.S_oeis_a265196
