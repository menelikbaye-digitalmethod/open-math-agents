import Mathlib

/-!
# OEIS A393880: growth rate of a(n)

Source: https://oeis.org/A393880

Credit: @max-otc

Claim: if A(x) = Sum_{n>=1} a(n) x^n satisfies Sum_{n>=0} (-1)^n A(x)^(n^2) = 1 - x - x^2, then a(n)^(1/n) tends to 1 + sqrt 3.
Conventions: offset 1. A is the unique power series with zero constant term satisfying A = x + x^2 + Sum_{n>=2} (-1)^n A^(n^2). It is computed by fixed-point iteration, and coefficient m is correct after m+1 steps. The truncated sum to n = m+2 is exact modulo x^(m+1). a 0 is the constant term 0 and is irrelevant for the limit. Real powers use exponent 1/n.
-/

namespace OMA.S_oeis_a393880

open PowerSeries

/-- One iteration step, truncated for precision m: X + X^2 + Sum_{j<m+1} (-1)^j B^((j+2)^2). -/
noncomputable def step (m : ℕ) (B : PowerSeries ℤ) : PowerSeries ℤ :=
  X + X ^ 2 + ∑ j ∈ Finset.range (m + 1), (-1 : PowerSeries ℤ) ^ j * B ^ ((j + 2) ^ 2)

/-- a n: coefficient of x^n in A(x), via m+1 iterations from 0 at precision m = n. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff (R := ℤ) n ((step n)^[n + 1] 0)

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / n)) Filter.atTop
    (nhds (1 + Real.sqrt 3)) := by
  sorry

end OMA.S_oeis_a393880
