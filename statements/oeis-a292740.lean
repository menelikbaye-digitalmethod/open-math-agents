import Mathlib

/-!
# OEIS A292740: n with no partition into distinct odd cubes

Source: https://oeis.org/A292740
Credit: Sudharsan Rajendiran

A292740 lists the indices `k` such that A292547(k) = 0, where A292547(n) is the number of partitions
of `n` into distinct odd cubes, with g.f. `Product_{k>=1} (1 + x^((2k-1)^3))` (offset 0). The entry conjectures that there are no terms after
`212594`, i.e. A292547(n) ≠ 0 for every `n > 212594` (tested for `n < 6.3 * 10^7`).

Conventions: the coefficient of `x^n` of the infinite product equals that of the finite product
over `1 ≤ k ≤ n`, since the remaining factors are `1 + O(x^(n+1))`; we define A292547(n) this way, in
formal power series over `ℕ` (the coefficient counts the subsets of distinct odd cubes summing to `n`).
-/

namespace OMA.S_oeis_a292740

open PowerSeries

/-- A292547(n): the coefficient of `x^n` in `Product_{k>=1} (1 + x^((2k-1)^3))`. -/
noncomputable def c (n : ℕ) : ℕ :=
  coeff n (∏ k ∈ Finset.Icc 1 n, (1 + X ^ ((2 * k - 1) ^ 3) : PowerSeries ℕ))

theorem main : ∀ n : ℕ, 212594 < n → c n ≠ 0 := by
  sorry

end OMA.S_oeis_a292740
