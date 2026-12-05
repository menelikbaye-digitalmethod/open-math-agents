import Mathlib

/-!
# Must a space that is locally injective image of ℝⁿ be a manifold?

Source: https://mathoverflow.net/questions/420509 (183orbco3, CC BY-SA 4.0).
Credit: @jeremyfo

The source: suppose `X ⊆ ℝᵐ` is such that for any `x ∈ X` and any open `U ⊆ ℝᵐ` that contains
`x`, there exists a smaller open set `V ⊆ U` also containing `x`, so that `V ∩ X` is the image
of some injective continuous map `f : ℝⁿ → ℝᵐ`. Any `n`-manifold embedded in `ℝᵐ` clearly
satisfies this property; conversely must such an `X` be an `n`-manifold?

`main` states the positive answer for all `n` and `m`. A counterexample is a proof of the
negation of `main`.

Reading choices, where the source leaves something implicit:
* `X` carries the subspace topology. It is then Hausdorff and second countable, so being an
  `n`-manifold means being locally homeomorphic to `ℝⁿ`: there is an atlas of homeomorphisms
  from open subsets of `X` onto open subsets of `ℝⁿ` (Mathlib's `ChartedSpace`).
* Each map `f` is defined on all of `ℝⁿ`, as the author confirms in the comments.

Status, from the answers under the source (not part of the statement): two answers outline an
argument for a positive answer when `n = 1`; nothing is settled there for `n ≥ 2`.

Not stated here: the case `n = 1` alone, and the smooth variants the source mentions (each `f`
smooth, or each `f` an immersion and `X` a smooth manifold).
-/

namespace OMA.S_mo_420509

/-- The hypothesis of the source: every point of `X` has arbitrarily small open neighbourhoods
`V` in `ℝᵐ` such that `V ∩ X` is the image of an injective continuous map `ℝⁿ → ℝᵐ`. -/
def IsLocallyInjectiveImage (n m : ℕ) (X : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x ∈ X, ∀ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U → x ∈ U →
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        Continuous f ∧ Function.Injective f ∧ Set.range f = V ∩ X

theorem main :
    ∀ (n m : ℕ) (X : Set (EuclideanSpace ℝ (Fin m))),
      IsLocallyInjectiveImage n m X →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) := by
  sorry

end OMA.S_mo_420509
