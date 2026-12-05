import Mathlib

/-!
# Havens: the "nested" definition implies the "touching" one

Source: https://mathoverflow.net/questions/501609
Credit: @MBMMurad

Seymour and Thomas (1993) define a haven of order k as a map β assigning to each X ⊆ V(G) with
|X| < k a connected component of G - X such that β(X) and β(Y) touch (intersect or are joined by an
edge) for all such X, Y ("type 1"). Johnson, Robertson, Seymour and Thomas (2001) instead require
β(Y) ⊆ β(X) whenever X ⊆ Y ("type 2"). Every type 1 haven is a type 2 haven, and each paper relates
its havens of order k to treewidth at least k - 1, which would imply that a graph has a type 1 haven
of order k iff it has a type 2 haven of order k. The asker asks for a simple proof of the remaining
direction. We state it: every finite graph with a type 2 haven of order k has a type 1 haven of
order k.

Conventions: G is a finite simple graph; β is defined on all finite vertex sets, and only its values
on sets of size less than k matter. A component of G - X is the vertex set of a connected component
of the subgraph induced on the complement of X.
-/

namespace OMA.S_mo_501609

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `C` is the vertex set of a connected component of `G - X`. -/
def IsComponentOf (G : SimpleGraph V) (X : Finset V) (C : Set V) : Prop :=
  ∃ (c : V) (hc : c ∉ X), C = {v | ∃ hv : v ∉ X,
    (G.induce {x | x ∉ X}).Reachable ⟨c, hc⟩ ⟨v, hv⟩}

/-- `A` and `B` touch: they intersect or some edge joins them. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a = b ∨ G.Adj a b

/-- A type 1 haven of order `k` (Seymour-Thomas): components whose values pairwise touch. -/
def IsHaven1 (G : SimpleGraph V) (k : ℕ) (β : Finset V → Set V) : Prop :=
  (∀ X : Finset V, X.card < k → IsComponentOf G X (β X)) ∧
    ∀ X Y : Finset V, X.card < k → Y.card < k → Touch G (β X) (β Y)

/-- A type 2 haven of order `k` (Johnson-Robertson-Seymour-Thomas): components, nested under
inclusion of the deleted sets. -/
def IsHaven2 (G : SimpleGraph V) (k : ℕ) (β : Finset V → Set V) : Prop :=
  (∀ X : Finset V, X.card < k → IsComponentOf G X (β X)) ∧
    ∀ X Y : Finset V, X ⊆ Y → Y.card < k → β Y ⊆ β X

/-- A finite graph with a type 2 haven of order `k` also has a type 1 haven of order `k`. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∃ β, IsHaven2 G k β) → ∃ β, IsHaven1 G k β := by
  sorry

end OMA.S_mo_501609
