import Mathlib

/-!
# OEIS A323557: parity of a q-series coefficient

Source: https://oeis.org/A323557
Credit: Sudharsan Rajendiran

A323557 has g.f. `Sum_{n>=0} x^n (1 + x^n)^n / (1 + x^(n+1))^(n+1)` (offset 0). The OEIS page
conjectures (verified for the initial 32600 terms) that odd terms occur only at positions `n(n+1)`,
`n ≥ 0`. We state: for every `k`, if `a(k)` is odd then `k = n(n+1)` for some `n`.

Conventions: power series are over `ℤ`; `1/(1 + x^m)` (for `m ≥ 1`) is written as the series
`Sum_j (-1)^j x^(m j)`, i.e. `PowerSeries.mk fun i => if m ∣ i then (-1)^(i/m) else 0`. Since the
`n`-th summand is a multiple of `x^n`, the coefficient of `x^k` only involves the summands with
`n ≤ k`, so `a(k)` is the coefficient of `x^k` in the finite partial sum over `0 ≤ n ≤ k`.
-/

namespace OMA.S_oeis_a323557

/-- The power series `1/(1 + x^m) = Sum_j (-1)^j x^(m j)` over `ℤ` (for `m ≥ 1`). -/
def invOnePlus (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => if m ∣ i then (-1) ^ (i / m) else 0

open PowerSeries in
/-- A323557(k): the coefficient of `x^k` in `Sum_{n>=0} x^n (1 + x^n)^n / (1 + x^(n+1))^(n+1)`. -/
noncomputable def a (k : ℕ) : ℤ :=
  coeff k (∑ n ∈ Finset.range (k + 1), X ^ n * (1 + X ^ n) ^ n * invOnePlus (n + 1) ^ (n + 1))

theorem main : ∀ k : ℕ, Odd (a k) → ∃ n : ℕ, k = n * (n + 1) := by
  sorry

end OMA.S_oeis_a323557
