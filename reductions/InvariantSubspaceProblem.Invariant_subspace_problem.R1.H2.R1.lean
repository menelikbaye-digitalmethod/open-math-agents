import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1

-- Reduction InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2.R1 of step InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2
-- Credit: @Oceanswave

/-!
# Unit-Norm Normalization for the Invariant Subspace Problem on `ℓ²(ℕ, ℂ)`

Any bounded operator `T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)` whose shifts `T - z • id` are all
injective with dense range must be nonzero (since `ℓ²(ℕ, ℂ)` is nontrivial, ruling out
`T = 0` at `z = 0`). Rescaling `S = (‖T‖⁻¹ : ℂ) • T` yields an operator with unit operator
norm `‖S‖ = 1` whose shifts `S - w • id` remain injective with dense range, and every closed
nontrivial `S`-invariant subspace is also `T`-invariant.
-/

namespace OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1

open scoped lp

def H1 : Prop :=
  (∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ = 1 →
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T)) →
  (∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T))

def H2 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ = 1 →
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T)

theorem main : H1 → H2 → OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1
