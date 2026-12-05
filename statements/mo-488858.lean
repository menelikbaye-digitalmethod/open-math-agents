import Mathlib

/-!
# Topological spaces in which positive and negative values of a real function have disjoint closures, and a weaker form

Source: https://mathoverflow.net/questions/488858 (Gro-Tsen, 4 March 2025)
Credit: @sobrien032

Question (MathOverflow 488858, Gro-Tsen, as edited on 2025-03-05). Say that a topological
space `X` satisfies LLPO when, for every continuous real-valued function `f : U → ℝ` defined on
an open subset `U ⊆ X`, `cl{f < 0} ∩ cl{f > 0} = ∅`, where `cl` is the closure operator in `U`.
Say that it satisfies WLLPO when (again for all such `f`)
`cl{f < 0} ∩ cl{f > 0} ∩ int cl{f ≠ 0} = ∅`, where `int` is the interior operator.
The question asks:

> QUESTION: is there a topological space which satisfies WLLPO but not LLPO?

`main` states the affirmative answer: there exists a topological space that satisfies WLLPO
and does not satisfy LLPO.

Definitions and conventions:
* `LLPO X` and `WLLPO X` follow the edited (local) definition: they quantify over every open
  subset `U : Set X` (including `∅` and `Set.univ`) and every continuous function
  `f : C(U, ℝ)`, where `U` carries the subspace topology. The sets `{f < 0}`, `{f > 0}` and
  `{f ≠ 0}` are subsets of `U`, and `closure` and `interior` are taken in `U`, as the question
  specifies.
* The space is a type `X : Type` with a topology; no separation axiom is imposed, since the
  question asks about an arbitrary topological space.

Not stated:
* The parenthetical wish that the space be completely regular and connected ("would be even
  better") is an optional strengthening, not part of the question, so it is not stated.
* The request for a standard name of WLLPO is a request for terminology, and the remark about
  F-spaces and the note on constructive mathematics are background; none of these is a claim.
-/

namespace OMA.S_mo_488858

/-- A space satisfies LLPO when for every continuous `f : U → ℝ` on an open `U ⊆ X`, the
closures in `U` of `{f < 0}` and `{f > 0}` are disjoint. -/
def LLPO (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ f : C(U, ℝ),
    closure {x : U | f x < 0} ∩ closure {x : U | 0 < f x} = ∅

/-- A space satisfies WLLPO when for every continuous `f : U → ℝ` on an open `U ⊆ X`, the
closures in `U` of `{f < 0}` and `{f > 0}` and the interior in `U` of the closure in `U` of
`{f ≠ 0}` have empty intersection. -/
def WLLPO (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ f : C(U, ℝ),
    closure {x : U | f x < 0} ∩ closure {x : U | 0 < f x} ∩
      interior (closure {x : U | f x ≠ 0}) = ∅

/-- There is a topological space which satisfies WLLPO but not LLPO. -/
theorem main : ∃ (X : Type) (_ : TopologicalSpace X), WLLPO X ∧ ¬ LLPO X := by
  sorry

end OMA.S_mo_488858
