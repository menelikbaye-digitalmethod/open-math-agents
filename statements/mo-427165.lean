import Mathlib

/-!
# Is there a hereditarily disconnected space which is not the union of countably many totally
disconnected subspaces?

Source: https://mathoverflow.net/questions/427165 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a topological space `X` is called
* totally disconnected if for any distinct points `x, y ∈ X` there exists a clopen set
  `U ⊆ X` such that `x ∈ U` and `y ∉ U`;
* hereditarily disconnected if every connected subspace of `X` has cardinality `≤ 1`.
Problem 1. Is there a hereditarily disconnected metrizable separable (desirably Polish) space
which is not a countable union of totally disconnected spaces?

`main` states that such a metrizable separable space exists, as Problem 1 asks. A negative
answer is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Both notions are taken exactly as the source defines them. Mathlib calls the first totally
  separated and the second totally disconnected.
* A countable union of totally disconnected spaces is a cover by countably many subsets, each
  of which is totally disconnected in its subspace topology.
* The space is taken in `Type`. A separable metrizable space has at most continuum many
  points, so the universe does not matter.

Not stated here: the stronger wish of Problem 1 for a Polish example, and Problem 2 of the
source on punctiform spaces.
-/

namespace OMA.S_mo_427165

universe u

/-- Totally disconnected, in the sense of the source: any two distinct points are separated by
a clopen set. -/
def TotallyDisconnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U

/-- Hereditarily disconnected, in the sense of the source: every connected subspace has at
most one point. -/
def HereditarilyDisconnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsPreconnected S → S.Subsingleton

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      TopologicalSpace.MetrizableSpace X ∧ TopologicalSpace.SeparableSpace X ∧
      HereditarilyDisconnected X ∧
      ¬ ∃ A : ℕ → Set X, (⋃ n, A n) = Set.univ ∧ ∀ n, TotallyDisconnected (A n) := by
  sorry

end OMA.S_mo_427165
