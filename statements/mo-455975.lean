import Mathlib

/-!
# Arhangel'skii's problem revisited

Source: https://mathoverflow.net/questions/455975 (Santi Spadaro, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a space has points G_δ when every point is the intersection of countably many open
sets. A space of countable extent is a space where every closed discrete set is countable.
QUESTION: is there a ZFC example of a Hausdorff space with countable extent, points G_δ, and
cardinality larger than the continuum?

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A closed discrete set is a closed set whose subspace topology is discrete.
* ZFC example: `main` is the existence statement in Lean with its standard axioms, with no
  set-theoretic hypothesis added.
* The space is taken in `Type`, which contains types of cardinality larger than the continuum.

Status, from the comments under the source (not part of the statement): commenters point out
that the space of all ordinals of countable cofinality below a large enough cardinal, with the
order topology, is such an example, and the author agrees.
-/

namespace OMA.S_mo_455975

/-- Points G_δ: every point is the intersection of countably many open sets. -/
def PointsGδ (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsGδ ({x} : Set X)

/-- Countable extent: every closed discrete subset is countable. -/
def CountableExtent (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ CountableExtent X ∧ PointsGδ X ∧
        Cardinal.continuum < Cardinal.mk X := by
  sorry

end OMA.S_mo_455975
