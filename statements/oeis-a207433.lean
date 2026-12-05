import Mathlib

/-!
# OEIS A207433: a q-series with q = (1-x^3)/(1-x)

Source: https://oeis.org/A207433
Credit: Sudharsan Rajendiran

A207433 has g.f. `Sum_{n>=0} Product_{k=1..n} (q^k - 1)` where `q = (1-x^3)/(1-x)`. The OEIS entry
gives, based on a conjecture of Peter Bala in A158690, the alternative g.f.
`Sum_{n>=0} q^(-n^2) * Product_{k=1..n} (q^(2k-1) - 1)`.

Conventions: we work in formal power series over `ℚ` with `q = 1 + X + X^2` (which equals
`(1-x^3)/(1-x)`), and `q^(-1)` is the power series inverse `q⁻¹` (well defined since `q` has constant
term `1`). Since `q^k - 1` is divisible by `X` for `k ≥ 1`, the `m`-th summand of either series has
order at least `m`, so the coefficient of `x^n` of the infinite sum equals the coefficient of `x^n`
of the partial sum over `m = 0..n`. We define `a n` as that coefficient of the defining series and
state that the coefficients of the conjectured series agree with `a n` for every `n` (offset 0).
-/

namespace OMA.S_oeis_a207433

open PowerSeries

/-- The power series `q = (1-x^3)/(1-x) = 1 + x + x^2` over `ℚ`. -/
noncomputable def q : PowerSeries ℚ := 1 + X + X ^ 2

/-- A207433(n): the coefficient of `x^n` in `Sum_{m>=0} Product_{k=1..m} (q^k - 1)`, computed from
the partial sum over `m ≤ n` (later summands have order greater than `n`). -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n (∑ m ∈ Finset.range (n + 1), ∏ k ∈ Finset.Icc 1 m, (q ^ k - 1))

theorem main : ∀ n : ℕ,
    coeff n (∑ m ∈ Finset.range (n + 1),
      q⁻¹ ^ (m ^ 2) * ∏ k ∈ Finset.Icc 1 m, (q ^ (2 * k - 1) - 1)) = a n := by
  sorry

end OMA.S_oeis_a207433
