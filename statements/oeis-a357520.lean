import Mathlib

/-!
# OEIS A357520: Expansion of Product_{k>=0} (1 - x^Lucas(k))

Source: https://oeis.org/A357520
Credit: Sudharsan Rajendiran

A357520(n) (offset 0) is the coefficient of `x^n` in `Product_{k>=0} (1 - x^Lucas(k))`, where the
Lucas numbers are `L(0) = 2`, `L(1) = 1`, `L(k+2) = L(k+1) + L(k)`. Ira M. Gessel conjectured
(Mar 28 2026) that these numbers are all in `{-2, -1, 0, 1, 2}`.

Conventions: the expansion is in `PowerSeries ℤ`. Since `L(k) > n` for `k ≥ n + 2`, the factors with
`k ≥ n + 2` do not affect the coefficient of `x^n`, so `a(n)` is the coefficient of `x^n` in the
finite product over `k < n + 2`.
-/

namespace OMA.S_oeis_a357520

/-- The Lucas numbers: `L(0) = 2`, `L(1) = 1`, `L(k+2) = L(k+1) + L(k)`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas (k + 1) + lucas k

open PowerSeries in
/-- A357520(n): the coefficient of `x^n` in `Product_{k>=0} (1 - x^Lucas(k))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  coeff n (∏ k ∈ Finset.range (n + 2), (1 - X ^ lucas k : PowerSeries ℤ))

theorem main : ∀ n : ℕ, |a n| ≤ 2 := by
  sorry

end OMA.S_oeis_a357520
