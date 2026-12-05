import Mathlib

/-!
# Partitions of the reals such that closures of partition elements are saturated

Source: https://mathoverflow.net/questions/276991
Credit: @lucataco

The question considers a partition `P` of a set `S` and a unary set operation `u` such that for
each `A ∈ P` the set `uA` is saturated with respect to `P` (a union of elements in `P`), and then
states the specific question as a conjecture:

  Conjecture. Let `X` be a connected finite topological space. Let `u` be the closure operation
  on `ℝ` under the usual topology. Then there exists a partition `P` of `ℝ` satisfying the
  condition stated above, such that the quotient `ℝ/P` is homeomorphic to `X`.

Status on the page: there is one answer (answer 278047), written by the asker, mathematrucker.
It verifies the conjecture for every nonempty connected space with at most five points by listing
an explicit partition for each of them. The page has no proof for spaces with more points; the
asker writes that all of the evidence so far points to the truth of the conjecture. So the general
case is not settled on the page, and the proof submitted with this statement is ours. (The
conjecture amounts to saying that every finite connected space is the image of `ℝ` under a
continuous open map; we believe that this is known in the literature on the topological semantics
of modal logic, in the line of the McKinsey-Tarski theorem, but nothing of the kind is cited on
the page.)

What `main` states: the conjecture, for every finite connected space, with no bound on the number
of points.

Conventions and encoding.
* A partition of `ℝ` is given by its equivalence relation `P : Setoid ℝ`; the elements of the
  partition are the equivalence classes, `P.classes : Set (Set ℝ)`.
* `closure A` is the closure in the usual topology of `ℝ`. Saturated is written out exactly as in
  the question: `closure A` is the union `⋃₀ T` of some family `T` of elements of the partition.
* `ℝ/P` is `Quotient P` with the quotient topology (Mathlib's instance on `Quotient`), and
  homeomorphic to `X` means `Nonempty (Quotient P ≃ₜ X)`.
* A finite topological space is a type with `[TopologicalSpace X] [Finite X]`. Connected is
  Mathlib's `ConnectedSpace`, which includes nonemptiness; this agrees with the page (the answer
  speaks of nonempty connected spaces, and for the empty space the claim would fail for the silly
  reason that a quotient of `ℝ` is never empty).
* `X` ranges over `Type` (universe 0); every finite space is homeomorphic to one living there.

Not stated here: the request for references on the general framework (arbitrary operations `u`),
and the closing side question of which spaces really need a Cantor-set construction.
-/

namespace OMA.S_mo_276991

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [Finite X] [ConnectedSpace X],
      ∃ P : Setoid ℝ,
        (∀ A ∈ P.classes, ∃ T : Set (Set ℝ), T ⊆ P.classes ∧ closure A = ⋃₀ T) ∧
          Nonempty (Quotient P ≃ₜ X) := by
  sorry

end OMA.S_mo_276991
