import Mathlib

/-!
# A373034: Triangle read by rows: T(n,k) is the number of edge subsets E of the n-dimensional hypercube graph such that E contains a path between two given nodes at Hamming distance k, 0 <= k <= n.

Source: https://oeis.org/A373034
Credit: @sobrien032

Definition (Pontus von Brömssen, 2024): the m-dimensional hypercube has vertices
given by m Boolean coordinates, with edges between vertices at Hamming distance one.
T(m,k) counts edge subsets connecting a given pair of vertices at distance k. We
use the all-false vertex and the vertex whose first k bits are true. Cube
symmetries make the count independent of the choice of pair. An edge subset is
represented by the spanning simple graph with exactly those edges. Reachability
allows the length-zero path, so T(m,0) counts all edge subsets.

The OEIS offset is 0,2. Row and column labels start at zero, the row indexed m
has columns 0 through m, and row 0 is the singleton 1. The second offset
component records the flattened position of the first term exceeding 1 in
absolute value, counting that position from one. We read the (n+1)-st row as
the row indexed n+1. Nonincreasing means comparing each pair of adjacent
entries, T(n+1,k+1) ≤ T(n+1,k) for 0 ≤ k ≤ n.

The bunkbed graph is the Cartesian product of the base cube and the complete
graph on two vertices. It has the edges of the base cube in each layer and a
post between the two copies of each vertex. Each edge, including each post,
is retained independently with probability 1/2. Thus the probability of a
connection is the number of connecting edge subsets divided by 2 raised to
the number of edges, the denominator A061301(m) when the graph is the m-cube.
The bunkbed assertion compares, for every base pair u and v (possibly equal),
the probability from (u,false) to (v,false) with that from (u,false) to (v,true),
with the same-layer probability required to be at least as large.

"The bunkbed conjecture (the version where all edges, including the posts, have the same probability 1/2 of being retained) holds for the n-dimensional hypercube graph if and only if the (n+1)-st row is nonincreasing."
-/

namespace OMA.S_oeis_a373034

/-- The cube graph, with one undirected edge for each pair at Hamming distance one. -/
def cube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := hammingDist u v = 1
  symm.symm u v h := (hammingDist_comm v u).trans h
  loopless.irrefl u := by simp

/-- The vertex with the first `k` coordinates set to true. -/
def initialOnes (n k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

/-- The number of retained edge sets connecting the specified vertices. -/
noncomputable def connectionCount {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {H : SimpleGraph V // H ≤ G ∧ H.Reachable u v}

/-- The probability of a connection under independent half-retention of each edge. -/
noncomputable def connectionProbability {V : Type*} [Finite V]
    (G : SimpleGraph V) (u v : V) : ℚ :=
  (connectionCount G u v : ℚ) / 2 ^ Nat.card G.edgeSet

/-- OEIS A373034's entry in row `n`, column `k`, for `k ≤ n`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  connectionCount (cube n) (fun _ => false) (initialOnes n k)

/-- Two copies of the cube, with one post per vertex. -/
def bunkbed (n : ℕ) : SimpleGraph ((Fin n → Bool) × Bool) :=
  (cube n).boxProd ⊤

/-- The uniform half-retention bunkbed assertion for the cube of dimension `n`. -/
def bunkbedHolds (n : ℕ) : Prop :=
  ∀ u v : Fin n → Bool,
    connectionProbability (bunkbed n) (u, false) (v, true) ≤
      connectionProbability (bunkbed n) (u, false) (v, false)

/-- The equivalence in the entry, for every nonnegative base dimension. -/
theorem main : ∀ n : ℕ, bunkbedHolds n ↔ ∀ k : ℕ, k ≤ n → T (n + 1) (k + 1) ≤ T (n + 1) k := by
  sorry

end OMA.S_oeis_a373034
