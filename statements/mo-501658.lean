import Mathlib

open scoped InnerProductSpace
open TopologicalSpace

namespace OMA.S_mo_501658

section Definitions

variable {A R E : Type} [CStarAlgebra A] [CStarAlgebra R] [PartialOrder R]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module R E] [CStarModule R E]

/-- A complex-linear *-action by adjointable right-module maps. -/
structure LeftAction where
  operator : A →ₙ+* (E →L[R] E)
  scalar (c : ℂ) (a : A) (x : E) : operator (c • a) x = c • operator a x
  adjoint (a : A) (x y : E) :
    inner R (operator a x) y = inner R x (operator (star a) y)

def CyclicRange (a : LeftAction (A := A) (R := R) (E := E)) (P : E →L[R] E) : Prop :=
  ∃ ξ ∈ Set.range P,
    closure (↑(Submodule.span R (Set.range fun b : A => a.operator b ξ)) : Set E) = Set.range P

/-- An internal Hilbert direct sum, expressed by its summand projections. -/
structure CyclicSum (a : LeftAction (A := A) (R := R) (E := E)) where
  Index : Type
  proj : Index → (E →L[R] E)
  idempotent (i : Index) (x : E) : proj i (proj i x) = proj i x
  selfAdjoint (i : Index) (x y : E) : inner R (proj i x) y = inner R x (proj i y)
  orthogonal (i j : Index) (h : i ≠ j) (x : E) : proj i (proj j x) = 0
  invariant (i : Index) (b : A) (x : E) : proj i (a.operator b x) = a.operator b (proj i x)
  cyclic (i : Index) : CyclicRange a (proj i)
  sum (x : E) : HasSum (fun i => proj i x) x

/-- Being an orthogonal correspondence summand of a Hilbert direct sum of cyclic correspondences. -/
def IsSummandOfCyclicSum (a : LeftAction (A := A) (R := R) (E := E)) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℂ K)
    (_ : Module R K) (_ : CStarModule R K) (_ : CompleteSpace K) (_ : IsScalarTower ℂ R K)
    (b : LeftAction (A := A) (R := R) (E := K)) (_ : CyclicSum b)
    (I : E →L[R] K) (S : K →L[R] E),
    (∀ x, S (I x) = x) ∧
    (∀ x y, inner R (I x) y = inner R x (S y)) ∧
    (∀ u x, I (a.operator u x) = b.operator u (I x)) ∧
    (∀ u y, S (b.operator u y) = a.operator u (S y))

end Definitions

theorem main : ∀ (A R E : Type) [CStarAlgebra A] [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] [SeparableSpace A] [SeparableSpace R] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Module R E] [CStarModule R E] [CompleteSpace E] [SeparableSpace E]
    [IsScalarTower ℂ R E] (a : LeftAction (A := A) (R := R) (E := E)),
    a.operator 1 = 1 → IsSummandOfCyclicSum a := by sorry

end OMA.S_mo_501658
