import Mathlib

/-!
# Banach space properties defined by compact operators, strictly singular operators and strictly cosingular operators

Source: https://mathoverflow.net/questions/295554
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

For Banach spaces `X, Y` the post writes `K(X,Y)` for the compact operators, `S(X,Y)` for the
strictly singular operators and `SC(X,Y)` for the strictly cosingular operators from `X` to `Y`.
`T` is strictly singular when there is no infinite-dimensional closed subspace `M` of `X` such
that `T` restricted to `M` is an isomorphism onto its image, that is, bounded below:
`c * ‖x‖ ≤ ‖T x‖` on `M` for some `c > 0`. `T` is strictly cosingular when there is no closed
subspace `N` of `Y` of infinite codimension (`Y ⧸ N` infinite-dimensional) such that
`Q_N ∘ T : X → Y ⧸ N` is onto.

Definition 1: `X` has property I if `K(X,Y) = S(X,Y)` for every Banach space `Y`.
Definition 2: `Y` has property II if `K(X,Y) = SC(X,Y)` for every Banach space `X`.
The post recalls that `c_0` has property I and `l_1` has property II, and asks:

* Question 1: is there a Banach space with property I besides `c_0`?
* Question 3: is there a Banach space with property II besides `l_1`?

Every finite-dimensional space has both properties for trivial reasons, and so does every space
isomorphic to `c_0` (resp. `l_1`), so besides `c_0` is read as: infinite-dimensional and not
isomorphic to `c_0` (and the same for `l_1`). `main` is the conjunction of the two questions:
there is such a space with property I, and there is such a space with property II.

Conventions: real Banach spaces; an operator is a bounded linear map `X →L[ℝ] Y`; a compact
operator is Mathlib's `IsCompactOperator`; the equality of the two sets of operators is stated
as an equivalence for every operator; `c_0` is `ZeroAtInftyContinuousMap ℕ ℝ` (sequences tending
to zero, sup norm) and `l_1` is `lp (fun _ : ℕ => ℝ) 1`; isomorphic means linearly homeomorphic
(`≃L[ℝ]`). The two spaces asked for live in `Type`; the spaces quantified over in the two
properties range over an arbitrary universe.

Not formalized: Question 2 (whether property I is interesting) asks for an opinion.
-/

namespace OMA.S_mo_295554

universe u v

/-- `T` is strictly singular: on no infinite-dimensional closed subspace `M` of `X` is `T`
bounded below (an isomorphism onto its image). -/
def StrictlySingular {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ M : Submodule ℝ X, IsClosed (M : Set X) → ¬ FiniteDimensional ℝ M →
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, c * ‖x‖ ≤ ‖T x‖

/-- `T` is strictly cosingular: for no closed subspace `N` of `Y` of infinite codimension is
`Q_N ∘ T : X → Y ⧸ N` onto. -/
def StrictlyCosingular {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) : Prop :=
  ∀ N : Submodule ℝ Y, IsClosed (N : Set Y) → ¬ FiniteDimensional ℝ (Y ⧸ N) →
    ¬ Function.Surjective (N.mkQ ∘ T)

/-- Property I: `K(X,Y) = S(X,Y)` for every Banach space `Y`. -/
def PropertyI (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y),
    IsCompactOperator T ↔ StrictlySingular T

/-- Property II: `K(X,Y) = SC(X,Y)` for every Banach space `X`. -/
def PropertyII (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (T : X →L[ℝ] Y),
    IsCompactOperator T ↔ StrictlyCosingular T

/-- Questions 1 and 3: there is an infinite-dimensional Banach space, not isomorphic to `c_0`,
with property I, and there is an infinite-dimensional Banach space, not isomorphic to `l_1`,
with property II. -/
theorem main :
    (∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      ¬ FiniteDimensional ℝ X ∧ IsEmpty (X ≃L[ℝ] ZeroAtInftyContinuousMap ℕ ℝ) ∧
        PropertyI.{0, v} X) ∧
    (∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y),
      ¬ FiniteDimensional ℝ Y ∧ IsEmpty (Y ≃L[ℝ] lp (fun _ : ℕ => ℝ) 1) ∧
        PropertyII.{0, v} Y) := by
  sorry

end OMA.S_mo_295554
