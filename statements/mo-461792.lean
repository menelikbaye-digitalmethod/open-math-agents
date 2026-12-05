import Mathlib

/-!
# A copy of `c₀` in the projective tensor square of a reflexive space

Source: https://mathoverflow.net/questions/461792

Question: Bourgain and Pisier constructed Banach spaces `X` such that the projective tensor product
`X ⊗̂_π X` contains an isomorphic copy of `c₀`. Does there exist a reflexive Banach space `Y` such
that `Y ⊗̂_π Y` contains an isomorphic copy of `c₀`? `main` states that there is one. As the
question notes, such a `Y` must fail the approximation property.

Conventions:
* The scalars are real. `Y` is reflexive when the canonical embedding of `Y` into its bidual is
  onto.
* `Y ⊗̂_π Y` is the completion of the algebraic tensor product `Y ⊗ Y` (written
  `⨂[ℝ] _ : Fin 2, Y`) for the projective norm, which is the norm Mathlib puts on it.
* `c₀` is the space of real sequences tending to `0` with the supremum norm, here
  `ZeroAtInftyContinuousMap ℕ ℝ`. A normed space `Z` contains an isomorphic copy of `c₀` when
  there are a bounded linear map `T : c₀ → Z` and `c > 0` with `c ‖x‖ ≤ ‖T x‖` for every `x`.
* `Y` is taken in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_461792

open scoped TensorProduct

/-- `Y` is reflexive: the canonical embedding of `Y` into its bidual is onto. -/
def IsReflexive (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

/-- The projective tensor product `Y ⊗̂_π Y`: the completion of `Y ⊗ Y` for the projective norm. -/
abbrev ProjTensorSquare (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Type _ :=
  UniformSpace.Completion (⨂[ℝ] _ : Fin 2, Y)

/-- The normed space `Z` contains an isomorphic copy of `c₀`. -/
def ContainsCZero (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∃ T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] Z, ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖

theorem main :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      IsReflexive Y ∧ ContainsCZero (ProjTensorSquare Y) := by
  sorry

end OMA.S_mo_461792
