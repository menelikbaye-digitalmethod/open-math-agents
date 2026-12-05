import Mathlib

/-!
# Finite nonempty point sets over the quadratic compositum

Source: https://mathoverflow.net/questions/212906 (Pablo, 2015-08-03; CC BY-SA).
Credit: @Toolbloxindex

Let $K$ be the compositum of all quadratic extensions of $\mathbb{Q}$.
Is there a (geometrically irreducible) smooth variety $V/\mathbb{Q}$
 such that $V(K)$ is nonempty and finite?

Conventions: The base field is Mathlib's `ℚ`. Inside `AlgebraicClosure ℚ`, use
`IntermediateField.adjoin` to generate $K$ from every element whose square is rational.
A variety is a separated finite-type scheme over `Spec ℚ`, using `Spec` of the associated
commutative ring object. The ampleness context calls for positive Krull dimension,
encoded by `topologicalKrullDim` on the underlying space. Smoothness and geometric
irreducibility are Mathlib's properties of the structure morphism. A $K$-point is a
scheme morphism from `Spec K` whose composite with the structure morphism is the map
induced by the field inclusion. `Nonempty` and `Finite` apply to the type of all such points.

Not stated here: The characterization in terms of ampleness and the expected answer,
the abelian-variety and elliptic-curve cases including the Jarden–Frey result, Pop's
question for the maximal abelian extension, Faltings-type finiteness for extensions
unramified outside finitely many primes, questions for other abelian extensions with
infinitely many ramified primes, the Fermat-curve and solvable-extension questions,
possible applications of elliptic-curve modularity to the totally real compositum,
and the comments on heights, the Northcott and Bogomolov properties, and PAC fields.
-/

namespace OMA.S_mo_212906

open AlgebraicGeometry CategoryTheory

/-- The subfield of a fixed algebraic closure generated over ℚ by all square roots of rationals. -/
noncomputable def quadraticCompositum : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ
    {x : AlgebraicClosure ℚ | ∃ d : ℚ, x ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) d}

/-- The morphism from the spectrum of the quadratic compositum to the spectrum of ℚ. -/
noncomputable def compositumToBase :
    Spec (CommRingCat.of ↥quadraticCompositum) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ↥quadraticCompositum))

/-- Points over the quadratic compositum on a scheme equipped with its structure map to Spec ℚ. -/
def compositumPoints (V : Scheme.{0}) (v : V ⟶ Spec (CommRingCat.of ℚ)) : Type :=
  {p : Spec (CommRingCat.of ↥quadraticCompositum) ⟶ V // p ≫ v = compositumToBase}

theorem main :
    ∃ (V : Scheme.{0}) (v : V ⟶ Spec (CommRingCat.of ℚ)),
      LocallyOfFiniteType v ∧ QuasiCompact v ∧ IsSeparated v ∧
        Smooth v ∧ GeometricallyIrreducible v ∧ (0 < topologicalKrullDim V) ∧
        Nonempty (compositumPoints V v) ∧ Finite (compositumPoints V v) := by
  sorry

end OMA.S_mo_212906
