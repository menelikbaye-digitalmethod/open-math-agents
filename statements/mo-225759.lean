import Mathlib

/-!
# Exotic line arrangements

Source: https://mathoverflow.net/questions/225759
Credit: @ssepic

The question (as asked): for line arrangements `𝒜 = {l₁, …, l_m}` in `ℂP²` let
`M(𝒜) = ℂP² \ ⋃ lₖ` be the complement manifold. If `M(𝒜)` and `M(ℬ)` are homeomorphic, are they
necessarily diffeomorphic? (Otherwise, exhibit homeomorphic but non-diffeomorphic complements.)
The answer on the page says this is still open. `main` states the affirmative answer.

Formalization of the complement (Mathlib has no smooth manifold structure on `ℂP²`):
* For a nonempty arrangement, a projective change of coordinates sends `l₁` to the line at
  infinity, and `ℂP²` minus that line is the affine chart `ℂ²`. So `M(𝒜)` is diffeomorphic to
  `ℂ² \ ⋃_{k ≥ 2} lₖ`, the complement of the `m - 1` distinct affine lines `lₖ ∩ ℂ²` (any two
  of them may be parallel or meet). Conversely every finite set of distinct affine lines in `ℂ²`,
  together with the line at infinity, is a projective arrangement. Hence nonempty arrangements up
  to this identification are exactly finite sets of affine complex lines in `ℂ²`, with complement
  `ℂ² \ ⋃ S`.
* The empty arrangement has complement `ℂP²`, which is compact, while every other complement is a
  nonempty open subset of `ℂ²` with nonempty boundary, hence not compact; so the only homeomorphic
  pair involving it is `(∅, ∅)`, for which the claim is trivial. `main` therefore quantifies over
  finite sets of affine lines.
* An affine complex line is an affine subspace of `ℂ × ℂ` over `ℂ` whose direction has complex
  dimension `1`. The complement is an open subset of `ℂ × ℂ` and carries the smooth structure of
  an open subset of the real vector space `ℂ × ℂ ≅ ℝ⁴` (model `𝓘(ℝ, ℂ × ℂ)`); "diffeomorphic" means
  a `C^∞` diffeomorphism, "homeomorphic" a homeomorphism.
-/

namespace OMA.S_mo_225759

open scoped Manifold ContDiff

/-- Affine complex lines in `ℂ²`. -/
def IsComplexLine (l : AffineSubspace ℂ (ℂ × ℂ)) : Prop :=
  Module.finrank ℂ l.direction = 1

/-- The complement of a finite set of affine complex lines, as an open subset of `ℂ²`. -/
def complement (S : Finset (AffineSubspace ℂ (ℂ × ℂ))) : TopologicalSpace.Opens (ℂ × ℂ) where
  carrier := (⋃ l ∈ S, (l : Set (ℂ × ℂ)))ᶜ
  is_open' := by
    refine (Set.Finite.isClosed_biUnion S.finite_toSet fun l _ => ?_).isOpen_compl
    exact l.isClosed_direction_iff.mp (Submodule.closed_of_finiteDimensional _)

theorem main :
    ∀ S T : Finset (AffineSubspace ℂ (ℂ × ℂ)), (∀ l ∈ S, IsComplexLine l) →
      (∀ l ∈ T, IsComplexLine l) →
      Nonempty (complement S ≃ₜ complement T) →
      Nonempty (Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (complement S) (complement T) ∞) := by
  sorry

end OMA.S_mo_225759
