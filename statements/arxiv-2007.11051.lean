import Mathlib

/-!
# Draconian sequence count for a complete graph minus a matching

Robert Davis and Tianran Chen, *Computing Volumes of Adjacency Polytopes via
Draconian Sequences*, Proposition 10. https://arxiv.org/abs/2007.11051

A matching is encoded by its involution on the vertices, fixing unmatched
vertices. A multiset of size N−1 encodes a weak composition of N−1 by
its vertex multiplicities. The strict neighborhood inequalities leave
the central binomial coefficient minus the number of matched vertices.
This is the combinatorial count used by the paper's volume formula.
-/

namespace OMA.S_arxiv_2007_11051

open Finset

def closedNeighbors {n : ℕ} (m : Fin n → Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => ∃ u ∈ S, m u = u ∨ m u ≠ v

def Draconian {n : ℕ} (m : Fin n → Fin n) (s : Sym (Fin n) (n - 1)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty →
    (((s : Multiset (Fin n)).filter fun v => v ∈ S).card) < (closedNeighbors m S).card

theorem main : ∀ n : ℕ, 2 < n → ∀ m : Fin n → Fin n, Function.Involutive m →
    Nat.card {s : Sym (Fin n) (n - 1) // Draconian m s} =
      (2 * (n - 1)).choose (n - 1) -
        (univ.filter fun v => m v ≠ v).card := by
  sorry

end OMA.S_arxiv_2007_11051
