import Mathlib

/-!
# A069931: Asymptotic average order of |{1 <= k <= n : k | sigma(n)}|

Source: https://oeis.org/A069931
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A069931: Number of k, 1 <= k <= n, such that k divides sigma(n).

Statement:
Asymptotically (still conjectured): sum_{k=1..n} a(k) = C*n*log(n)^2 + o(n*log(n)^2)
with C = 0.35...

Conventions:
- Formalized as the existence of a positive constant `C > 0` such that
  `(Sum_{k=1..n} a(k)) / (n * (log n)^2) -> C` as `n -> infinity`.
-/

namespace OMA.S_oeis_a069931

/-- `A069931(n)`: number of `k` in `1..n` dividing `sigma(n)`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => k ∣ n.divisors.sum id)).card

theorem main :
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((∑ k ∈ Finset.Icc 1 n, (a k : ℝ))) / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2))
        Filter.atTop (nhds C) := by
  sorry

end OMA.S_oeis_a069931
