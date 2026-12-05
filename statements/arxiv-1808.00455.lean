import Mathlib

/-!
# On the sizes of vertex-$k$-maximal $r$-uniform hypergraphs

Source: https://arxiv.org/abs/1808.00455
Credit: @faddat

Conjecture 2 of the paper: Let k, r be integers with k, r >= 2. Then for
sufficiently large n, every vertex-k-maximal r-uniform hypergraph H on n vertices satisfies
|E(H)| <= C(n,r) - C(n-k,r) + (n/k - 2) C(k,r).
(For r = 2 this is a conjecture of Mader on vertex-k-maximal graphs; the paper proves the
case k < r.)

Definitions, all taken literally from the introduction of the paper.

* A hypergraph is a pair (V, E) with V a finite set and E a set of subsets of V. Here the
  ambient vertex set is `Fin n`, a hypergraph on n vertices is given by its edge set
  `E : Finset (Finset (Fin n))` (vertex set all of `Fin n`), and it is r-uniform if all edges
  have cardinality r. Sub-hypergraphs are pairs `(V', E')` with `E' ⊆ E` and every edge of
  `E'` contained in `V'`.
* A walk alternates vertices and edges with consecutive vertices in a common edge, and
  (V, E) is connected if every two vertices of V are joined by a path (equivalently a walk):
  `Conn V E` says any two vertices of V are related by the reflexive transitive closure of
  the relation of lying in a common edge. In particular hypergraphs with at most one vertex
  are connected.
* H - X is the hypergraph induced on V \ X, i.e. with the edges of H contained in V \ X.
  X ⊆ V is a vertex-cut if H - X is disconnected (`IsCut`).
* kappa(H) is the minimum size of a vertex-cut if H has one, and |V| - 1 otherwise.
  `KappaGe V E m` expresses kappa(V, E) >= m without subtraction: every vertex-cut has at
  least m elements, and if there is no vertex-cut then m + 1 <= |V|.
* kappa-bar(H) is the maximum of kappa(H') over sub-hypergraphs H' of H; `KbarGt E k` says
  kappa-bar > k, i.e. some sub-hypergraph has kappa >= k + 1.
* H is vertex-k-maximal if kappa-bar(H) <= k but kappa-bar(H + e) > k for every r-subset e
  of the vertex set that is not an edge of H (`VertexMaximal`).

The bound is stated over the reals since n/k need not be an integer. The quantifier
`for sufficiently large n` is `∃ N, ∀ n ≥ N` with N allowed to depend on k and r (for
n >= k the truncated subtraction `n - k` is the true one).

Sanity check: a brute-force enumeration with these literal definitions gives, for
(n, r, k) = (4,2,2), (5,2,2), (6,2,2), (4,3,2), (5,3,2), all vertex-k-maximal hypergraphs
having between C(n,r) - C(n-k,r) (the proven sharp lower bound) and the conjectured upper
bound many edges, with the upper bound 10 attained for (6,2,2); for n < 2k, e.g. (5,2,3),
the upper bound fails, which is why n must be large.
-/

namespace OMA.S_arxiv_1808_00455

/-- The hypergraph with vertex set `V` and edge set `E` is connected. -/
def Conn {n : ℕ} (V : Finset (Fin n)) (E : Finset (Finset (Fin n))) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (fun a b => ∃ e ∈ E, a ∈ e ∧ b ∈ e) u v

open Classical in
/-- `X` is a vertex-cut of `(V, E)`: removing `X` leaves a disconnected hypergraph. -/
def IsCut {n : ℕ} (V : Finset (Fin n)) (E : Finset (Finset (Fin n)))
    (X : Finset (Fin n)) : Prop :=
  X ⊆ V ∧ ¬ Conn (V \ X) (E.filter (fun e => e ⊆ V \ X))

/-- The vertex-connectivity of `(V, E)` is at least `m`. -/
def KappaGe {n : ℕ} (V : Finset (Fin n)) (E : Finset (Finset (Fin n))) (m : ℕ) : Prop :=
  (∀ X, IsCut V E X → m ≤ X.card) ∧ ((∀ X, ¬ IsCut V E X) → m + 1 ≤ V.card)

/-- Some sub-hypergraph of the hypergraph with edge set `E` has vertex-connectivity `> k`. -/
def KbarGt {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ (V' : Finset (Fin n)) (E' : Finset (Finset (Fin n))),
    E' ⊆ E ∧ (∀ e ∈ E', e ⊆ V') ∧ KappaGe V' E' (k + 1)

open Classical in
/-- The `r`-uniform hypergraph on `Fin n` with edge set `E` is vertex-`k`-maximal. -/
def VertexMaximal {n : ℕ} (r k : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ¬ KbarGt E k ∧ ∀ e : Finset (Fin n), e.card = r → e ∉ E → KbarGt (insert e E) k

/-- For large n, vertex-k-maximal r-uniform hypergraphs on n vertices have at most
C(n,r) - C(n-k,r) + (n/k - 2) C(k,r) edges. -/
theorem main :
    ∀ (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r),
   
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = r) → VertexMaximal r k E →
      (E.card : ℝ) ≤ (n.choose r : ℝ) - ((n - k).choose r : ℝ)
        + ((n : ℝ) / (k : ℝ) - 2) * (k.choose r : ℝ) := by
  sorry

end OMA.S_arxiv_1808_00455
