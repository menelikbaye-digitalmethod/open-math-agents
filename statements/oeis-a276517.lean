import Mathlib

/-!
# OEIS A276517: indices of zero coefficients of Product_{k>=1} (1 - x^(k^2))

Source: https://oeis.org/A276517
Credit: Sudharsan Rajendiran

A276517 lists the indices `k` such that A276516(k) = 0, where A276516 is the expansion of
`Product_{k>=1} (1 - x^(k^2))` (offset 0). The entry conjectures that there are no terms after
`7169`, i.e. A276516(n) ≠ 0 for every `n > 7169` (tested for `n < 10^7`).

Conventions: the coefficient of `x^n` of the infinite product equals that of the finite product
over `1 ≤ k ≤ n`, since the remaining factors are `1 + O(x^(n+1))`; we define A276516(n) this way, as
an integer, in formal power series over `ℤ`.
-/

namespace OMA.S_oeis_a276517

open PowerSeries

/-- A276516(n): the coefficient of `x^n` in `Product_{k>=1} (1 - x^(k^2))`. -/
noncomputable def c (n : ℕ) : ℤ :=
  coeff n (∏ k ∈ Finset.Icc 1 n, (1 - X ^ (k ^ 2) : PowerSeries ℤ))

theorem main : ∀ n : ℕ, 7169 < n → c n ≠ 0 := by
  sorry

end OMA.S_oeis_a276517
