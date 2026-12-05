import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# When is the profinite completion of a Noetherian group ring also Noetherian?

Source: https://mathoverflow.net/questions/401192

The completion is the inverse limit over all finite-index two-sided ideals, with the topology
induced by the product of discrete finite quotients. Topological finite generation means that
the span of a finite set is dense in the submodule. The Noetherian condition uses left modules.

The criterion for a general group with Noetherian integral group ring uses only the finite
quotients of that ring. In every compatible family of left ideals of those quotients, one bound
must work for the numbers of generators of all family members. For finitely generated abelian
groups the completion is Noetherian exactly when the group is finite. The infinite cyclic case
disproves unconditional transfer.
-/

namespace OMA.S_mo_401192

universe u

/-- The ideals that define the profinite topology on a ring. -/
structure FiniteIndexIdeal (R : Type u) [Ring R] where
  ideal : Ideal R
  [twoSided : ideal.IsTwoSided]
  [finiteQuotient : Finite (R ⧸ ideal)]

instance {R : Type u} [Ring R] (I : FiniteIndexIdeal R) : I.ideal.IsTwoSided :=
  I.twoSided

instance {R : Type u} [Ring R] (I : FiniteIndexIdeal R) : Finite (R ⧸ I.ideal) :=
  I.finiteQuotient

instance {R : Type u} [Ring R] (I : FiniteIndexIdeal R) : TopologicalSpace (R ⧸ I.ideal) :=
  ⊥

instance {R : Type u} [Ring R] (I : FiniteIndexIdeal R) : DiscreteTopology (R ⧸ I.ideal) :=
  ⟨rfl⟩

/-- The inverse limit ring inside the product of finite quotients. -/
def completionSubring (R : Type u) [Ring R] : Subring (∀ I : FiniteIndexIdeal R, R ⧸ I.ideal) where
  carrier := {x | ∀ (I J : FiniteIndexIdeal R) (h : I.ideal ≤ J.ideal),
    Ideal.Quotient.factor h (x I) = x J}
  one_mem' := by intro I J h; exact (Ideal.Quotient.factor h).map_one
  mul_mem' hx hy := by
    intro I J h
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx I J h) (hy I J h))
  zero_mem' := by intro I J h; exact (Ideal.Quotient.factor h).map_zero
  add_mem' hx hy := by
    intro I J h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx I J h) (hy I J h))
  neg_mem' hx := by
    intro I J h
    exact (map_neg _ _).trans (congrArg Neg.neg (hx I J h))

/-- The profinite completion as a topological ring. -/
abbrev ProfiniteCompletion (R : Type u) [Ring R] := ↥(completionSubring R)

/-- A submodule is topologically finitely generated if a finite set spans a dense subset of it. -/
def TopologicallyFG {R M : Type u} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  ∃ S : Set M, S.Finite ∧ closure (Submodule.span R S : Set M) = (N : Set M)

/-- Closed submodules of topologically finitely generated modules are topologically finitely
generated. -/
def TopologicallyNoetherian (R : Type u) [Ring R] [TopologicalSpace R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul R M],
    TopologicallyFG (⊤ : Submodule R M) →
    ∀ N : Submodule R M, IsClosed (N : Set M) → TopologicallyFG N

/-- A compatible family has equal images along the quotient maps. Its generator bound may
depend on the family. A list of length `n` can contain zeros to pad a shorter generating list. -/
def FiniteQuotientCriterion (R : Type u) [Ring R] : Prop :=
  ∀ J : (I : FiniteIndexIdeal R) → Ideal (R ⧸ I.ideal),
    (∀ (I K : FiniteIndexIdeal R) (h : I.ideal ≤ K.ideal),
      (J I).map (Ideal.Quotient.factor h) = J K) →
    ∃ n : ℕ, ∀ I : FiniteIndexIdeal R, ∃ v : Fin n → R ⧸ I.ideal,
      Ideal.span (Set.range v) = J I

theorem main :
    (∀ (G : Type u) [Group G], IsNoetherianRing (MonoidAlgebra ℤ G) →
      (TopologicallyNoetherian (ProfiniteCompletion (MonoidAlgebra ℤ G)) ↔
        FiniteQuotientCriterion (MonoidAlgebra ℤ G))) ∧
    (∀ (G : Type u) [CommGroup G] [Group.FG G],
      TopologicallyNoetherian (ProfiniteCompletion (MonoidAlgebra ℤ G)) ↔ Finite G) ∧
    (IsNoetherianRing (MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
      ¬ TopologicallyNoetherian (ProfiniteCompletion (MonoidAlgebra ℤ (Multiplicative ℤ)))) :=
  by sorry

end OMA.S_mo_401192
