import Mathlib

/-!
# OEIS A279486: indices of zero coefficients of Product_{k>=1} (1 - x^(k^3))

Source: https://oeis.org/A279486
Credit: Sudharsan Rajendiran

A279486 lists the indices `k` such that A279484(k) = 0, where A279484 is the expansion of
`Product_{k>=1} (1 - x^(k^3))` (offset 0). The entry conjectures that there are no terms after
`353684`, i.e. A279484(n) ≠ 0 for every `n > 353684` (tested for `n < 10^6`).

Conventions: the coefficient of `x^n` of the infinite product equals that of the finite product
over `1 ≤ k ≤ n`, since the remaining factors are `1 + O(x^(n+1))`; we define A279484(n) this way, as
an integer, in formal power series over `ℤ`.
-/

namespace OMA.S_oeis_a279486

open PowerSeries

/-- A279484(n): the coefficient of `x^n` in `Product_{k>=1} (1 - x^(k^3))`. -/
noncomputable def c (n : ℕ) : ℤ :=
  coeff n (∏ k ∈ Finset.Icc 1 n, (1 - X ^ (k ^ 3) : PowerSeries ℤ))

theorem main : ∀ n : ℕ, 353684 < n → c n ≠ 0 := by
  sorry

end OMA.S_oeis_a279486
