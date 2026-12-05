import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The second-stage prime-gap density conjecture (MathOverflow 271702)

Source: https://mathoverflow.net/questions/271702/about-gpy-conjecture-generalization

This is the conjecture on the cardinality of the multiset A₂ in the post.
Index primes from zero, so p(0) = 2. The condition p(i+1) < p(N) then
gives exactly the gap indices in `Finset.range (N - 1)`.
-/

namespace OMA.S_mo_271702

open scoped BigOperators

/-- The gap between consecutive primes at indices `i` and `i + 1`. -/
noncomputable def gap (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i

/-- Mean of the gaps whose upper endpoint is strictly below the prime at
index `i`. The mean is set to zero for an empty range. -/
noncomputable def priorMean (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (i - 1), (gap j : ℝ)) / ((i - 1 : ℕ) : ℝ)

/-- Count qualifying gap indices, not distinct gap sizes. -/
noncomputable def secondStageCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N - 1)).filter
    (fun i => (gap i : ℝ) < priorMean i)).card

/-- The conjectured limiting proportion is ∫₀¹ exp(-t) dt = 1 - exp(-1). -/
theorem main :
    Filter.Tendsto (fun N : ℕ => (secondStageCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 - Real.exp (-1))) := by
  sorry

end OMA.S_mo_271702
