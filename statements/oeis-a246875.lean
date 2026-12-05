import Mathlib

/-!
# A246875: `a(n) = (Sum_{k=0..n-1} C(n-1,k)^2*C(-n-1,k)^2/C(k+2,2))/n`

Source: https://oeis.org/A246875
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A246875(n) (offset 1) is `(Sum_{k=0..n-1} C(n-1,k)^2*C(-n-1,k)^2/C(k+2,2))/n`:
1, 2, 13, 134, 1783, 27950, 491335, ... (Zhi-Wei Sun proved that `a(n)` is always an integer.)

Conjecture (Zhi-Wei Sun): the sequence `a(n+1)/a(n)` (`n > 0`) is strictly increasing to the
limit `17+12*sqrt(2)`, and the sequence `a(n+1)^(1/(n+1))/a(n)^(1/n)` (`n > 1`) is strictly
decreasing to the limit 1.

Formalization notes:
* `C(-n-1,k) = (-1)^k * C(n+k,k)`, so `C(-n-1,k)^2 = C(n+k,k)^2`; the terms are computed as
  real numbers (they are in fact positive integers), which reproduces all listed terms.
* The statement is the conjunction of the four claims: `a(n+1)/a(n)` is strictly increasing
  for `n > 0` and tends to `17 + 12*sqrt(2)`; `a(n+1)^(1/(n+1))/a(n)^(1/n)` is strictly
  decreasing for `n > 1` and tends to 1.
-/

namespace OMA.S_oeis_a246875

/-- A246875(n), as a real number. -/
noncomputable def a (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n,
      ((n - 1).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2 / ((k + 2).choose 2 : ℝ)) / (n : ℝ)

/-- `a(n+1)/a(n)`. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  a (n + 1) / a n

/-- `a(n+1)^(1/(n+1)) / a(n)^(1/n)`. -/
noncomputable def rootRatio (n : ℕ) : ℝ :=
  a (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / a n ^ ((1 : ℝ) / (n : ℝ))

/-- The ratio increases strictly to `17 + 12√2`; the root ratio decreases strictly to 1. -/
theorem main :
    (∀ n : ℕ, 0 < n → ratio n < ratio (n + 1)) ∧
      Filter.Tendsto ratio Filter.atTop (nhds (17 + 12 * Real.sqrt 2)) ∧
      (∀ n : ℕ, 1 < n → rootRatio (n + 1) < rootRatio n) ∧
      Filter.Tendsto rootRatio Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a246875
