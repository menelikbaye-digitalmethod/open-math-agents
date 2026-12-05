import Mathlib

/-!
# Is the test function topology a Mackey topology?

Source: https://mathoverflow.net/questions/459591 (Jon, CC BY-SA 4.0).
Credit: @jeremyfo

The source: the space `C_c^∞(ℝ^d)` of compactly supported smooth functions, with its
canonical LF topology, is the space of test functions `𝓓(ℝ^d)`; its continuous dual is the
space of distributions. For a topological vector space `X` with chosen dual space `X'`, the
Mackey topology is the strongest locally convex topology for which the continuous dual is
`X'`. Is the canonical LF topology on `C_c^∞(ℝ^d)` equal to the Mackey topology induced by
the space of distributions?

`main` states the positive answer: every locally convex vector space topology on
`C_c^∞(ℝ^d)` with the same continuous linear functionals as the canonical LF topology is
coarser than the canonical LF topology.

Reading choices, where the source leaves something implicit:
* Test functions are complex valued, as the distributions of the source take complex values.
  The canonical LF topology is the one Mathlib puts on its space of test functions
  `𝓓(Ω, ℂ)`, here with `Ω` the whole space `ℝ^d`.
* The canonical LF topology is itself locally convex with the distributions as its dual, so
  it is the Mackey topology exactly when it is finer than every locally convex vector space
  topology having the same dual. In Mathlib's order on topologies, "finer" is `≤`.
* A locally convex vector space topology is one making addition and complex scalar
  multiplication continuous and having a base of convex neighbourhoods.

Status, from the comments under the source (not part of the statement): the comments say the
answer is yes, since the space of test functions is barrelled and barrelled spaces carry the
Mackey topology. No answer was posted.
-/

namespace OMA.S_mo_459591

open scoped Distributions

/-- The space of complex test functions on `ℝ^d`. -/
abbrev TestSpace (d : ℕ) : Type :=
  𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))), ℂ)

theorem main :
    ∀ (d : ℕ) (t : TopologicalSpace (TestSpace d)),
      @IsTopologicalAddGroup (TestSpace d) t _ →
      @ContinuousSMul ℂ (TestSpace d) _ _ t →
      @LocallyConvexSpace ℝ (TestSpace d) _ _ _ _ t →
      (∀ Λ : TestSpace d →ₗ[ℂ] ℂ, @Continuous (TestSpace d) ℂ t _ Λ ↔ Continuous Λ) →
      (inferInstance : TopologicalSpace (TestSpace d)) ≤ t := by
  sorry

end OMA.S_mo_459591
