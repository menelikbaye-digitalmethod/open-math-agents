import Mathlib

/-!
# Graham's pebbling conjecture

Source: https://arxiv.org/abs/1905.08683
(Kenter, Skipper, Wilson, Computing Bounds on Product-Graph Pebbling Numbers)
Credit: @faddat

From the abstract. Given a distribution of pebbles to the vertices of a graph, a pebbling
move removes two pebbles from a single vertex and places a single pebble on an adjacent
vertex. The pebbling number pi(G) is the smallest number such that, for any distribution
of pi(G) pebbles to the vertices of G and choice of root vertex r of G, there exists a
sequence of pebbling moves that places a pebble on r.

Graham conjectured that pi(G box H) <= pi(G) pi(H), where G box H is the Cartesian
product of G and H. While the conjecture has been verified for specific families of
graphs, in general it remains open.

In the paper (Conjecture 1) G and H are connected graphs; graphs are finite.
-/

namespace OMA.S_arxiv_1905_08683

open Classical in
/-- A pebbling move: remove two pebbles from a vertex `u` and add one pebble to a
neighbour `v` of `u`. -/
def Move {V : Type} (G : SimpleGraph V) (D D' : V → ℕ) : Prop :=
  ∃ u v : V, G.Adj u v ∧ 2 ≤ D u ∧
    ∀ w : V, D' w + (if w = u then 2 else 0) = D w + (if w = v then 1 else 0)

/-- From the distribution `D` some sequence of pebbling moves puts a pebble on `r`. -/
def Solvable {V : Type} (G : SimpleGraph V) (D : V → ℕ) (r : V) : Prop :=
  ∃ D' : V → ℕ, Relation.ReflTransGen (Move G) D D' ∧ 1 ≤ D' r

/-- The pebbling number of a finite graph: the least `n` such that every distribution of
`n` pebbles is solvable for every root. -/
noncomputable def pebblingNumber {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∀ D : V → ℕ, ∑ v, D v = n → ∀ r : V, Solvable G D r}

/-- Graham's conjecture: `π(G □ H) ≤ π(G) π(H)` for finite connected graphs. -/
theorem main : ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    pebblingNumber (G □ H) ≤ pebblingNumber G * pebblingNumber H := by
  sorry

end OMA.S_arxiv_1905_08683
