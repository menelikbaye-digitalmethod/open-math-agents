import Mathlib

/-!
# A370380: `A(n,0) = A003319(n+2)`

Source: https://oeis.org/A370380 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A370380 is the array `A(n,k) = (k+2)*A(n-1,k+1) + Sum_{j=0..k} A(n-1,j)` with `A(0,k) = 1`,
for `n, k ≥ 0`. Rows: `1, 1, 1, ...`; `3, 5, 7, ...`; `13, 29, 51, ...`; `71, 195, 409, ...`.

A003319 (indecomposable permutations, data `1, 1, 1, 3, 13, 71, 461, 3447, ...`) has the g.f.
`2 - 1/Sum_{k>=0} k! x^k`, which we use as the definition.

Conjecture (Mikhail Kurkov, Oct 27 2024): `A(n,0) = A003319(n+2)`.
-/

namespace OMA.S_oeis_a370380

open PowerSeries

/-- The array A370380, built row by row from the all-ones row `0`. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k => (k + 2) * A n (k + 1) + ∑ j ∈ Finset.range (k + 1), A n j

/-- A003319 as the coefficients of `2 - 1/Sum_{k>=0} k! x^k`. -/
noncomputable def A003319 (n : ℕ) : ℚ :=
  coeff n (2 - (PowerSeries.mk fun k => (k.factorial : ℚ))⁻¹)

/-- Kurkov's conjecture: the first column of A370380 is A003319 shifted by two. -/
theorem main : ∀ n : ℕ, (A n 0 : ℚ) = A003319 (n + 2) := by
  sorry

end OMA.S_oeis_a370380
