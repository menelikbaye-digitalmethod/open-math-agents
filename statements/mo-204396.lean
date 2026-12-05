import Mathlib

/-!
# Decomposing a weakly chordal graph into disjoint union of co-chordal graphs

Source: https://mathoverflow.net/questions/204396
Credit: @Aryan-Poonacha

Thanh Vu asks: I'm wondering if there exists a such a decomposition where:
• $H_1$ and $H_2$ are edge disjoint.
• $H_1-e$ is also co-chordal.

The question had no accepted answer on 2026-11-29. The negative answer and
counterexample here are this submission's own. Both conditions are included.
Graphs are finite and simple. A finite connected induced graph of order at
least five is a hole exactly when every vertex has degree two in it. The
complement of a four-cycle is a pair of independent edges.
-/

namespace OMA.S_mo_204396

open scoped Sym2

def HasLongHole {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ s : Finset V, 5 ≤ s.card ∧ (G.induce (s : Set V)).Connected ∧
    ∀ v ∈ s, ((s : Set V) ∩ G.neighborSet v).ncard = 2

def Apart {V : Type*} (G : SimpleGraph V) (a b c d : V) : Prop :=
  a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d

def InducedPair {V : Type*} (G : SimpleGraph V) (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj c d ∧ Apart G a b c d

def MatchingAtMostTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d p q : V, InducedPair G a b c d →
    ¬ (InducedPair G a b p q ∧ InducedPair G c d p q)

def CoChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ HasLongHole Gᶜ ∧ ∀ a b c d : V, ¬ InducedPair G a b c d

/-- The endpoints of the edge are a two-pair in the complement: they are
nonadjacent there and no induced path between them has length greater than two. -/
def CoPair {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ¬ ∃ (m : ℕ) (p : Fin (m + 1) ↪ V), 3 ≤ m ∧
    p 0 = a ∧ p (Fin.last m) = b ∧
    ∀ i j : Fin (m + 1), (Gᶜ).Adj (p i) (p j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem main :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (a b c d : V),
      ¬ HasLongHole G → ¬ HasLongHole Gᶜ → MatchingAtMostTwo G →
      InducedPair G a b c d → CoPair G a b → CoPair G c d →
      ∃ H K : SimpleGraph V, H ⊔ K = G ∧ CoChordal H ∧ CoChordal K ∧
        H.Adj a b ∧ K.Adj c d ∧ Disjoint H K ∧
        CoChordal (H.deleteEdges {s(a, b)}) := by
  sorry

end OMA.S_mo_204396
