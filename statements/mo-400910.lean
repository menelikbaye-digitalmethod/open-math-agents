import Mathlib

/-!
# Projective objects in the category of simplicial objects in an abelian category

Source: https://mathoverflow.net/questions/400910
Credit: @thomasfredrickson

The post quotes Weibel, *An Introduction to Homological Algebra*, Exercise 8.4.5: for an abelian
category `A`, an object `P` of the category `SA` of simplicial objects in `A` is projective if (and
only if) each `P_n` is projective in `A` and `P` is null-homotopic. The post asks whether this
characterization is right, and proposes as a counterexample the complex concentrated in degree 0
at a projective object, carried to `SA` by the Dold-Kan correspondence (projective, not
null-homotopic).

Known result: the counterexample is the poster's own (XT Chen, in the question), and a comment by
Jeremy Rickard on the question says the exercise is addressed in Weibel's errata
(sites.math.rutgers.edu/~weibel/Hbook-corrections.html). This file states the exercise as quoted.

Formalization notes:
* `SA` is Mathlib's `SimplicialObject A` (functors `SimplexCategoryᵒᵖ ⥤ A`), projectivity is
  Mathlib's `Projective`, and `P _⦋n⦌` is the object of `n`-simplices.
* `A` ranges over abelian categories that are locally small in the usual Mathlib sense: objects in
  `Type 1`, morphisms in `Type 0` (this includes `ModuleCat R` for every ring `R : Type`).
* "Null-homotopic" means that the identity of `P` is simplicially homotopic to the zero map, with
  Mathlib's combinatorial simplicial homotopy `CategoryTheory.SimplicialObject.Homotopy` (maps
  `h_i : P_n ⟶ P_(n+1)`, `0 ≤ i ≤ n`, with the face and degeneracy identities of Weibel 8.3.11).
  Since that notion has a direction, a homotopy in either direction is accepted.
* The characterization is read as "if and only if", as the post reads it: its example is
  projective but not null-homotopic.
-/

namespace OMA.S_mo_400910

open CategoryTheory CategoryTheory.Limits Simplicial

/-- `P` is null-homotopic: the identity of `P` is simplicially homotopic to `0`
(a homotopy in either direction). -/
def IsNullHomotopic {A : Type 1} [Category.{0} A] [Preadditive A]
    (P : SimplicialObject A) : Prop :=
  Nonempty (SimplicialObject.Homotopy (𝟙 P) 0) ∨ Nonempty (SimplicialObject.Homotopy 0 (𝟙 P))

/-- Weibel's Exercise 8.4.5 as quoted in the post: a simplicial object `P` in an abelian category
is projective iff each `P_n` is projective and `P` is null-homotopic. -/
theorem main :
    ∀ (A : Type 1) [Category.{0} A] [Abelian A] (P : SimplicialObject A),
      Projective P ↔ ((∀ n : ℕ, Projective (P _⦋n⦌)) ∧ IsNullHomotopic P) := by
  sorry

end OMA.S_mo_400910
