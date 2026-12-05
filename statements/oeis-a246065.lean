import Mathlib

/-!
# A246065: a(n) = Sum_{k=0..n} C(n,k)^2 * C(2k,k) / (2k-1)

Source: https://oeis.org/A246065
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` is an integer since `(2k-1) | C(2k,k)`; the sequence (offset 0) starts
-1, 1, 9, 39, 177, 927, 5463, ...

Conjecture (i) of Zhi-Wei Sun in A246065: the sequence `a(n+1)/a(n)` (`n = 2, 3, ...`) is strictly
increasing to the limit 9, and the sequence `a(n+1)^(1/(n+1)) / a(n)^(1/n)` (`n = 1, 2, 3, ...`)
is strictly decreasing to the limit 1.

Formalization notes:
* `a` is defined over the rationals by the displayed formula (for `k = 0` the term is `1/(-1)`),
  so no rounding convention for the division is involved.
* "strictly increasing to the limit 9" is stated as: strictly increasing from the index `n = 2`
  on, and convergent to 9; likewise for the second sequence from `n = 1` on with limit 1.
* The roots are real powers; `a(n) > 0` for `n ≥ 1`, so they are the usual positive roots.
* Part (ii) of the same OEIS conjecture (congruences) is not part of this statement.
-/

namespace OMA.S_oeis_a246065

open Filter Topology

/-- A246065(n) = `∑_{k=0}^{n} C(n,k)^2 C(2k,k) / (2k-1)`. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℚ)) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1)

/-- The ratio `a(n+1)/a(n)`. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  ((a (n + 1) : ℚ) : ℝ) / ((a n : ℚ) : ℝ)

/-- The quotient of consecutive roots `a(n+1)^(1/(n+1)) / a(n)^(1/n)`. -/
noncomputable def rootRatio (n : ℕ) : ℝ :=
  ((a (n + 1) : ℚ) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / ((a n : ℚ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Sun's conjecture (i) on A246065. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → ratio n < ratio (n + 1)) ∧
      Tendsto ratio atTop (𝓝 9) ∧
      (∀ n : ℕ, 1 ≤ n → rootRatio (n + 1) < rootRatio n) ∧
      Tendsto rootRatio atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a246065
