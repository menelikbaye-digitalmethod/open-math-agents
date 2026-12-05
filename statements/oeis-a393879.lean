import Mathlib

/-!
# OEIS A393879: Kotesovec's growth-rate conjecture

Source: https://oeis.org/A393879

Credit: @max-otc

A(x) = Sum a(n) x^n (offset 1, A(0) = 0) satisfies Sum_{n>=0} (-1)^n A^(n^2) = 1 - x - x^2 - x^3.
Equivalently A = (x+x^2+x^3) + Sum_{n>=2} (-1)^n A^(n^2), which is solved by iteration from 0.
Iterate k is correct through x^k, so a n is the coefficient of x^n in the n-th iterate.
Conjecture: a(n)^(1/n) tends to (2 + (53 - 3*sqrt(201))^(1/3) + (53 + 3*sqrt(201))^(1/3))/3.
-/

namespace OMA.S_oeis_a393879

open PowerSeries

/-- Iterates of the fixed point equation A = x+x^2+x^3 + Sum_{n>=2} (-1)^n A^(n^2),
with the sum truncated at n ≤ k+2 (higher terms do not affect coefficients up to x^(k+1)). -/
noncomputable def F : ℕ → PowerSeries ℤ
  | 0 => 0
  | k + 1 => X + X ^ 2 + X ^ 3 + ∑ n ∈ Finset.Icc 2 (k + 2), (-1 : PowerSeries ℤ) ^ n * (F k) ^ (n ^ 2)

/-- A393879 for n ≥ 1: coefficient of x^n in the n-th iterate. -/
noncomputable def a (n : ℕ) : ℤ := coeff n (F n)

theorem main : Filter.Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop
    (nhds ((2 + (53 - 3 * Real.sqrt 201) ^ ((1 : ℝ) / 3)
      + (53 + 3 * Real.sqrt 201) ^ ((1 : ℝ) / 3)) / 3)) := by
  sorry

end OMA.S_oeis_a393879
