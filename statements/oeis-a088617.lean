import Mathlib

/-!
# A088617: Asymptotic expected number of up-steps in a Schroeder n-path

Source: https://oeis.org/A088617
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A088617: Triangle read by rows: T(n,k) = C(n+k,n)*C(n,k)/(k+1), for n >= 0, k = 0..n.

Statement:
Conjecture: The expected number of U's in a Schroeder n-path is asymptotically sqrt(1/2)*n
for large n.

Conventions:
- `T(n, k)` counts Schroeder `n`-paths with `k` up-steps `U`, so the expected number of
  up-steps in a uniformly random Schroeder `n`-path is
  `(Sum_{k=0..n} k * T(n, k)) / (Sum_{k=0..n} T(n, k))`.
-/

namespace OMA.S_oeis_a088617

/-- The triangle entry `T(n, k) = C(n + k, n) * C(n, k) / (k + 1)`. -/
def T (n k : ℕ) : ℕ :=
  Nat.choose (n + k) n * Nat.choose n k / (k + 1)

/-- Expected number of up-steps in a uniformly random Schroeder `n`-path. -/
noncomputable def expectedUpSteps (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (T n k : ℝ)) /
    (∑ k ∈ Finset.range (n + 1), (T n k : ℝ))

theorem main :
    Filter.Tendsto (fun n : ℕ => expectedUpSteps n / (Real.sqrt (1 / 2) * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a088617
