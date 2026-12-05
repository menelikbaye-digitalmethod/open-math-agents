import Mathlib

/-!
# A159843: Sums of two rational cubes

Source: https://oeis.org/A159843
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture (Alpöge–Bhargava–Shnidman): The positive integers expressible as the sum of
two rational cubes (`n = x^3 + y^3` with `x, y ∈ ℚ`) have natural density `1/2`.
-/

namespace OMA.S_oeis_a159843

open Filter Topology

/-- A natural number `n` is a sum of two rational cubes. -/
def IsSumTwoRatCubes (n : ℕ) : Prop :=
  ∃ x y : ℚ, x ^ 3 + y ^ 3 = (n : ℚ)

/-- Count of positive integers `1 ≤ n ≤ N` that are sums of two rational cubes. -/
noncomputable def countSumTwoRatCubes (N : ℕ) : ℕ :=
  Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ IsSumTwoRatCubes n}

theorem main :
    Tendsto (fun N : ℕ => (countSumTwoRatCubes N : ℝ) / (N : ℝ))
      atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a159843
