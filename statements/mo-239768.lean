import Mathlib

/-!
# Reflexive subspaces of dual spaces

Source: https://mathoverflow.net/questions/239768
Credit: @Andyi955

The question asks whether for every Banach space `X`, its topological dual `X*` must contain an
infinite-dimensional reflexive subspace. We state this for infinite-dimensional real Banach
spaces `X` (ruling out the degenerate finite-dimensional case where `StrongDual ℝ X` has no
infinite-dimensional subspaces at all; the same question and counterexample `X = c₀` apply
over `ℂ`). A subspace `Y` of `StrongDual ℝ X` is reflexive if the canonical evaluation map
`NormedSpace.inclusionInDoubleDual ℝ Y` from `Y` into its double strong dual is surjective
(which automatically forces `Y` to be complete and hence closed in `StrongDual ℝ X`).
-/

namespace OMA.S_mo_239768

/-- A normed real vector space `Y` is reflexive if its canonical inclusion into its double
strong dual is surjective. -/
def IsReflexive (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ¬ FiniteDimensional ℝ X →
        ∃ Y : Subspace ℝ (StrongDual ℝ X),
          ¬ FiniteDimensional ℝ Y ∧ IsReflexive Y := by
  sorry

end OMA.S_mo_239768
