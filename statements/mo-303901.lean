import Mathlib

/-!
# Closedness of the partial order in complete Hausdorff semitopological semilattices

Source: https://mathoverflow.net/questions/303901 (Taras Banakh, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a semilattice is a commutative semigroup consisting of idempotents. Each
semilattice `X` carries a natural partial order defined by `x ≤ y` iff `xy = x`. A subset
`C ⊆ X` is called a chain if `xy ∈ {x, y}` for any `x, y ∈ C`. A topologized semilattice is a
semilattice endowed with a topology; it is called a semitopological semilattice if the
semilattice operation `X × X → X` is separately continuous. A topologized semilattice `X` is
called complete if each non-empty chain `C ⊆ X` has `inf C ∈ closure C` and
`sup C ∈ closure C`.

Problem 1. Is the partial order `≤` of a complete Hausdorff semitopological semilattice `X`
closed in `X × X`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A semilattice with its natural partial order is Mathlib's `SemilatticeInf`: the operation
  `xy` is `x ⊓ y`, and `x ≤ y` holds iff `x ⊓ y = x`. A chain in the sense of the source is a
  set of pairwise comparable elements (`IsChain (· ≤ ·)`).
* The operation is commutative, so separate continuity is stated for one variable.
* `inf C ∈ closure C` means that `C` has a greatest lower bound in `X` and it lies in the
  closure of `C`; likewise for `sup C` and a least upper bound.

Status (not part of the statement): the problem is from the Lviv Scottish Book (Banakh,
Bardyla, Gutik). The source records a positive answer when `X × X` is sequential, when `X` is
regular or functionally Hausdorff, and under two further separation axioms. No answer was
posted under the source.
-/

namespace OMA.S_mo_303901

universe u

/-- A topologized semilattice is complete when every non-empty chain `C` has an infimum and a
supremum, both lying in the closure of `C`. -/
def IsCompleteTopologizedSemilattice (X : Type u) [TopologicalSpace X] [SemilatticeInf X] :
    Prop :=
  ∀ C : Set X, C.Nonempty → IsChain (· ≤ ·) C →
    (∃ a : X, IsGLB C a ∧ a ∈ closure C) ∧ (∃ b : X, IsLUB C b ∧ b ∈ closure C)

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SemilatticeInf X],
      (∀ a : X, Continuous fun x : X => a ⊓ x) →
      IsCompleteTopologizedSemilattice X →
      IsClosed {p : X × X | p.1 ≤ p.2} := by
  sorry

end OMA.S_mo_303901
