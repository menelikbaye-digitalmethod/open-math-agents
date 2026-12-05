import Mathlib

/-!
# OEIS A202146: parity of a q-series coefficient

Source: https://oeis.org/A202146
Credit: Sudharsan Rajendiran

A202146 has g.f. `1/(1-x) + Sum_{n>=1} x^n/(1-x) * Product_{k=1..n} (1 - x^k)/(1 - x^(2k+1))`
(offset 0). The OEIS page conjectures that `a(k)` is odd if and only if `k = 3n(n+1)` for some
`n ≥ 0`. We state this for every `k ≥ 0`.

Conventions: power series are over `ℤ`; `1/(1 - x^m)` (for `m ≥ 1`) is written as the series
`Sum_j x^(m j)`, i.e. `PowerSeries.mk fun j => if m ∣ j then 1 else 0`. Since the `n`-th summand is a
multiple of `x^n`, the coefficient of `x^k` only involves the summands with `n ≤ k`, so `a(k)` is
the coefficient of `x^k` in the finite partial sum over `1 ≤ n ≤ k`.
-/

namespace OMA.S_oeis_a202146

/-- The power series `1/(1 - x^m) = Sum_j x^(m j)` over `ℤ` (for `m ≥ 1`). -/
def geom (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun j => if m ∣ j then 1 else 0

open PowerSeries in
/-- A202146(k): the coefficient of `x^k` in
`1/(1-x) + Sum_{n>=1} x^n/(1-x) * Product_{j=1..n} (1 - x^j)/(1 - x^(2j+1))`. -/
noncomputable def a (k : ℕ) : ℤ :=
  coeff k (geom 1 + ∑ n ∈ Finset.Icc 1 k,
    X ^ n * geom 1 * ∏ j ∈ Finset.Icc 1 n, ((1 - X ^ j) * geom (2 * j + 1)))

theorem main : ∀ k : ℕ, Odd (a k) ↔ ∃ n : ℕ, k = 3 * n * (n + 1) := by
  sorry

end OMA.S_oeis_a202146
