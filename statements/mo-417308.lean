import Mathlib

/-!
# Sum over simple paths formula for the multivariate matching polynomial

Source: https://mathoverflow.net/questions/417308
Credit: @xor2k

The question (MathOverflow 417308, 'How to determine the sign for the sum over all simple paths in
the graph') defines, for a graph G on v_1, ..., v_n with vertex variables x_i and edge variables
y_ij, the multivariate matching polynomial
  'M_G(x,y) = sum_{y_ij=(x_i x_j) in M} (-1)^k x_1...x_n (y_{i_1 j_1}...y_{i_k j_k})^2 /
   ((x_{i_1} x_{j_1})...(x_{i_k} x_{j_k})),
   where the sum is over all sets of mutually non-adjacent edges {y_{i_s,j_s}} and x_{i_s}, x_{j_s}
   are their end points.'
and 'Delta_ij(P) := P_i P_j - P P_ij', and says
  'We observe that it is always a sum of squares indexed by non self intersecting paths from v_i
   to v_j
   Delta_ij(M_G(x,y)) = sum_{p_ij in [v_i,v_j]} M_{G-p_ij}(x,y)^2 prod_{y in p_ij} y_uv^2.'
The posing sentence is
  'Question 1: How does one prove the first formula for Delta_ij(M_G(x,y)) ?'

What is stated: exactly this formula (Question 1), as an identity of polynomials. Left out: the
first part of the post (the sign of det D_ij for trees, the det and perm formulas for the
characteristic polynomials Phi_G, Psi_G), which is not what Question 1 asks. The copy of the post
available to us is cut off shortly after Question 1, so any further numbered question is not
visible and not stated.

Reading choices:
* G is a finite simple graph on an arbitrary finite vertex type V (the post: v_1, ..., v_n).
* Variables: x_v for every vertex v (`Sum.inl v`) and y_e for every unordered pair e
  (`Sum.inr e`, e in `Sym2 V`); only the y_e with e an edge of G occur. Coefficients are integers;
  an identity in Z[x, y] gives the identity over every commutative ring.
* A matching is a finite set of edges of G no two of which share a vertex (the empty set
  included, k = 0). Its term is (-1)^k times the product of x_v over the vertices v not covered by
  the matching times the product of y_e^2 over its edges, which is the quotient written in the post.
* For a vertex set S, `matchPoly G S` is the matching polynomial of the induced subgraph G[S]
  (matchings with all end points in S, product of x_v over uncovered v in S). M_G is
  `matchPoly G univ`, and M_{G-p} is `matchPoly G (univ \ vertices of p)`: 'G - p' deletes all
  vertices of the path p, as in the post ('deleting all vertices on the unique path').
* P_i is the derivative of P with respect to x_i (`MvPolynomial.pderiv`), P_ij the second mixed
  derivative; the post calls M_G multi-affine and uses Delta_ij in the stability criterion, where
  this is the standard sense.
* The sum is over all simple paths from i to j (`SimpleGraph.Path`, walks without repeated
  vertices), and the product is y_e^2 over the edges of the path.
* i and j are distinct vertices (paths from v_i to v_j, Delta_ij with two indices).

Numeric check: the identity with exactly these definitions was confirmed with sympy as an exact
polynomial identity on 40 random graphs with 2 to 6 vertices, all ordered pairs i, j (566 cases).

Disclosure: the copy of the page available to us (a dump ending April 2024) contains no answers;
later answers were not available. The identity is the multivariate form of the
Heilmann-Lieb / Godsil path formula for matching polynomials.
-/

namespace OMA.S_mo_417308

open MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `m` is a matching of the induced subgraph `G[S]`: a set of edges of `G`, all end points in
`S`, no two distinct edges sharing a vertex. -/
def IsMatchingIn (G : SimpleGraph V) (S : Finset V) (m : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ m, e ∈ G.edgeSet) ∧ (∀ e ∈ m, ∀ v ∈ e, v ∈ S) ∧
    (∀ e ∈ m, ∀ f ∈ m, e ≠ f → ∀ v ∈ e, v ∉ f)

open Classical in
/-- The finite set of all matchings of `G[S]`. -/
noncomputable def matchings (G : SimpleGraph V) (S : Finset V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter (IsMatchingIn G S)

open Classical in
/-- The vertices of `S` not covered by the edge set `m`. -/
noncomputable def unmatched (S : Finset V) (m : Finset (Sym2 V)) : Finset V :=
  S.filter (fun v => ∀ e ∈ m, v ∉ e)

/-- The term of a matching `m`: (-1)^|m| * prod of x_v over uncovered v in S * prod of y_e^2. -/
noncomputable def mterm (S : Finset V) (m : Finset (Sym2 V)) : MvPolynomial (V ⊕ Sym2 V) ℤ :=
  (-1) ^ m.card * (∏ v ∈ unmatched S m, X (Sum.inl v)) * ∏ e ∈ m, X (Sum.inr e) ^ 2

/-- The multivariate matching polynomial of the induced subgraph `G[S]`. -/
noncomputable def matchPoly (G : SimpleGraph V) (S : Finset V) : MvPolynomial (V ⊕ Sym2 V) ℤ :=
  ∑ m ∈ matchings G S, mterm S m

/-- Delta_ij(M_G) = sum over simple paths p from i to j of M_{G-p}^2 * prod_{e in p} y_e^2. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V), i ≠ j →
    pderiv (Sum.inl i) (matchPoly G Finset.univ) * pderiv (Sum.inl j) (matchPoly G Finset.univ)
      - matchPoly G Finset.univ *
        pderiv (Sum.inl i) (pderiv (Sum.inl j) (matchPoly G Finset.univ))
    = ∑ p : G.Path i j,
        matchPoly G (Finset.univ \ (p : G.Walk i j).support.toFinset) ^ 2 *
          ((p : G.Walk i j).edges.map
            (fun e => (X (Sum.inr e) : MvPolynomial (V ⊕ Sym2 V) ℤ) ^ 2)).prod := by
  sorry

end OMA.S_mo_417308
