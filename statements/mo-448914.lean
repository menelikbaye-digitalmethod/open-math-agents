import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Gaussian approximation of the characteristic function of Rademacher sum

Source: https://mathoverflow.net/questions/448914

For a square-summable real weight sequence `a : ℕ → ℝ`, the characteristic function
of the weighted Rademacher sum `∑' i, a i * ε i` is `∏' i, Real.cos (a i * t)`.
On the main lobe `∀ i, |a i * t| ≤ 1`, this characteristic function approximates the
Gaussian characteristic function `Real.exp (-(∑' i, a i ^ 2) * t ^ 2 / 2)` uniformly
in `t`, within `(∑' i, a i ^ 4) / (∑' i, a i ^ 2) ^ 2`.
-/

namespace OMA.S_mo_448914

/-- On the main lobe `∀ i, |a i * t| ≤ 1`, the characteristic function `∏' i, cos (a i * t)`
of a weighted Rademacher sum with square-summable weights `a` satisfies a `t`-independent
Gaussian approximation bound in terms of `∑' i, a i ^ 4` and `∑' i, a i ^ 2`. -/
theorem main :
    ∀ (a : ℕ → ℝ) (t : ℝ),
      Summable (fun i => a i ^ 2) →
      (∀ i, |a i * t| ≤ 1) →
      |∏' i, Real.cos (a i * t) - Real.exp (-(∑' i, a i ^ 2) * t ^ 2 / 2)| ≤
        (∑' i, a i ^ 4) / (∑' i, a i ^ 2) ^ 2 := by
  sorry

end OMA.S_mo_448914
