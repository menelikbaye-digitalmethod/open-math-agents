import Mathlib

/-!
# What is the n-th power of an adjacency matrix equal to?

Source: https://mathoverflow.net/questions/65118
Credit: @jaredwilder

READING CHOICES:
- The source asks how A^n relates to paths rather than walks, and explicitly asks
  for an algorithm to count cycle-free paths between any pair of vertices.
- V is finite, G a simple undirected graph, and A is the usual zero-one adjacency matrix.
- The source comments explicitly choose paths as walks with distinct vertices.
- The finite recursive enumeration of all length-n walks starts at u, follows
  neighbor sets, and ends at v. A path is exactly a walk with no repeated vertex.
- The algorithm filters that enumerable finite set for IsPath; this gives the
  exact count of simple paths of length n between u and v.
- The exact decomposition of (A^n)_{u,v} is into the simple-path count and the
  count of non-simple walks. This makes the obstruction to using A^n alone precise.
- No polynomial-time efficiency claim is made: counting paths can be exponential.
-/

namespace OMA.S_mo_65118

def simplePathCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (u v : V) : ℕ :=
  ((G.finsetWalkLength n u v).filter fun w => w.IsPath).card

def repeatedWalkCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (u v : V) : ℕ :=
  ((G.finsetWalkLength n u v).filter fun w => ¬ w.IsPath).card

/-- Exact finite-path counting algorithm and its correction to adjacency powers. -/
theorem main :
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (u v : V),
    (G.adjMatrix ℕ ^ n) u v =
        simplePathCount G n u v + repeatedWalkCount G n u v ∧
    simplePathCount G n u v =
        Fintype.card {w : G.Walk u v // w.IsPath ∧ w.length = n} := by
  sorry

end OMA.S_mo_65118
