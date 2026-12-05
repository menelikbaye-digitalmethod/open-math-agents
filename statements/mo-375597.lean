import Mathlib

/-!
# Outer automorphism group of posets

Source: https://mathoverflow.net/questions/375597/outer-automorphism-group-of-posets
Credit: @xor2k

The question (MathOverflow 375597) reads:
  Let $X$ be a finite poset (we can assume it is connected) and $A_K(X)$ the incidence algebra
  of $X$ over a field $K$.
  [...]
  Theorem: If there exists an element $x \in X$ such that every element is comparable to $x$,
  then every automorphism of $A_K(X)$ is the composition of an inner automorphism of $A_K(X)$
  and an automorphism of $X$.
  [...]
  Question: Is a classification of finite posets $X$ such that the outer automorphism group of
  $A_K(X)$ is always finite for any field $K$ known? In particular, what is any easy example
  such that the outer automorphism group can be infinite?

What is stated: that such an example exists, i.e. there are a finite connected poset X and a
field K for which the outer automorphism group of the incidence algebra A_K(X) is infinite.
The first part (whether a classification is known) asks about the literature and is not stated.

Where it is settled: the only answer on the page (score 2) quotes Theorem 2 of a paper of
Stanley (Aut(A_K(X)) is a semidirect product of (K^*)^(r-t) by Aut(X), with r and t dimensions
of mod 2 cycle spaces of the Hasse diagram) and names the four-element butterfly poset
x, y < z, w as the smallest example. The page was seen in the data dump of April 2024; later
answers and edits were not seen.

Conventions:
* The incidence algebra is Mathlib's `IncidenceAlgebra K X` with its `K`-algebra structure.
* Automorphisms are `K`-algebra automorphisms (`≃ₐ[K]`); an inner automorphism is
  `f ↦ u * f * u⁻¹` for a unit `u` of the algebra, given by `MulSemiringAction.toAlgAut` for the
  conjugation action `ConjAct (A_K(X))ˣ`. The outer automorphism group is the quotient of the
  automorphism group by the (normal) subgroup of inner automorphisms.
* Connected (the question says we can assume it): any two elements are joined by a finite chain
  of comparable elements. Finiteness of X is a `Fintype` instance; `LocallyFiniteOrder` and
  `DecidableEq` are the instances Mathlib needs to multiply in the incidence algebra.
-/

namespace OMA.S_mo_375597

/-- The poset is connected: any two elements are joined by a chain of comparable elements. -/
def PosetConnected (X : Type) [PartialOrder X] : Prop :=
  ∀ a b : X, Relation.ReflTransGen (fun s t : X => s ≤ t ∨ t ≤ s) a b

/-- The outer automorphism group of the incidence algebra `A_K(X)`: the group of `K`-algebra
automorphisms modulo the subgroup of inner automorphisms `f ↦ u * f * u⁻¹`. -/
abbrev OuterAut (K X : Type) [Field K] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X] :
    Type :=
  (IncidenceAlgebra K X ≃ₐ[K] IncidenceAlgebra K X) ⧸
    (MulSemiringAction.toAlgAut (ConjAct (IncidenceAlgebra K X)ˣ) K (IncidenceAlgebra K X)).range

/-- There are a finite connected poset `X` and a field `K` such that the outer automorphism
group of the incidence algebra `A_K(X)` is infinite. -/
theorem main : ∃ (X : Type) (_ : PartialOrder X) (_ : Fintype X) (_ : LocallyFiniteOrder X)
    (_ : DecidableEq X), PosetConnected X ∧
    ∃ (K : Type) (_ : Field K), Infinite (OuterAut K X) := by
  sorry

end OMA.S_mo_375597
