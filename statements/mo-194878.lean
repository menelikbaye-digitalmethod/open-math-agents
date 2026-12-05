import Mathlib

/-! # Convergence in distribution of stochastic equation solutions
Source: https://mathoverflow.net/questions/194878
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OMA.S_mo_194878

/-- Necessary one-time weak convergence in the special case of the question
with dimension one, deterministic common initial state zero, and a single
state-independent active jump channel of intensity one. The independent
rate-one Poisson clocks give the explicit solutions
`Xⁿ(t) = j n * N_(j n)(t)`, whose time-one laws appear below. All limiting
rates are zero, hence the limiting solution is the constant zero path.
Skorokhod convergence to this continuous deterministic path would imply the
asserted one-time weak convergence. Refuting this necessary consequence is
therefore a counterexample to the question, not a claim about arbitrary
processes reconstructed from their one-time laws. The displayed rate form
also ensures total jump intensity exactly one (when `j n ≠ 0`) and rules out
explosion. -/
theorem main :
    ∀ (β : ℕ → ℤ → ℤ → ℝ≥0) (j : ℕ → ℤ),
      (∀ n, j n ≠ 0) →
      (∀ n l x, β n l x = if l = j n then 1 else 0) →
      (∀ n l x, β n l x ≤ 1) →
      (∀ l x, Tendsto (fun n => β n l x) atTop (𝓝 0)) →
      ∀ f : BoundedContinuousFunction ℤ ℝ,
        Tendsto (fun n => ∫ y, f y ∂((poissonMeasure 1).map
          (fun k : ℕ => j n * (k : ℤ)))) atTop (𝓝 (f 0)) := by
  sorry

end OMA.S_mo_194878
