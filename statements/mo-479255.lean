import Mathlib

/-!
# Can a Feynman graph be an empty set?

Source: https://mathoverflow.net/questions/479255
Credit: @harryxo

The post asks whether the family of Feynman graphs can be empty for a choice
of interaction vertices and external legs. The parity obstruction described
in the answer says that vertices of even arity and an odd number of external
legs leave no possible Wick pairing.

Formalization notes
* `Fin p` labels the vertices and `Fin (arity k)` labels the half-edges at
  vertex `k`. These are zero-based versions of the labels in the question.
* The external legs form a finite set. A graph is a finite set of pairs of
  remaining half-edges, ordered by their vertex labels. In the reading given
  in the post, each remaining half-edge must occur exactly once, in either
  endpoint position. The two projections are injective and have disjoint
  images whose union is exactly the set of remaining half-edges.
* The theorem states that the family of admissible pairings can be empty
  even with some half-edges left to pair.
-/

namespace OMA.S_mo_479255

abbrev HalfEdge {p : ℕ} (arity : Fin p → ℕ) := Σ k : Fin p, Fin (arity k)

def IsFeynmanGraph {p : ℕ} {arity : Fin p → ℕ}
    (external : Finset (HalfEdge arity))
    (edges : Finset (HalfEdge arity × HalfEdge arity)) : Prop :=
  (∀ e ∈ edges, e.1.1 < e.2.1) ∧
  Set.InjOn Prod.fst (↑edges : Set (HalfEdge arity × HalfEdge arity)) ∧
  Set.InjOn Prod.snd (↑edges : Set (HalfEdge arity × HalfEdge arity)) ∧
  Disjoint (edges.image Prod.fst) (edges.image Prod.snd) ∧
  edges.image Prod.fst ∪ edges.image Prod.snd = Finset.univ \ external

theorem main : ∃ (p : ℕ) (arity : Fin p → ℕ) (external : Finset (HalfEdge arity)),
    0 < p ∧ (∀ k, 0 < arity k) ∧ (Finset.univ \ external).Nonempty ∧
      ¬ ∃ edges, IsFeynmanGraph external edges := by
  sorry

end OMA.S_mo_479255
