import Mathlib

/-!
# Magnitude of a vertex-transitive graph

Source: https://arxiv.org/abs/2604.03718, Proposition 2.3 (Junnosuke Koizumi and Ye Liu,
"Magnitude homology of real hyperplane arrangements")

For a finite simple graph G, the zeta matrix Z_G(q) has entries q ^ d(x, y), where d is the
graph distance, q is an indeterminate, and q ^ d(x, y) is read as 0 when there is no walk from
x to y. The magnitude Mag(G) is the sum of all entries of the inverse of Z_G(q), computed over
the field of rational functions ℚ(q). Proposition 2.3 says: if G is vertex-transitive, then for
every vertex g, Mag(G) equals the number of vertices divided by the sum over all vertices x of
q ^ d(g, x).

Modelling notes: the vertex set is a finite type V, connectedness is not assumed (as in the
paper), ℚ(q) is `RatFunc ℚ` with q = `RatFunc.X`, and the inverse is the matrix inverse of
Mathlib (the zeta matrix is in fact invertible over ℚ(q)). Vertex-transitivity means that for
any two vertices some graph automorphism sends the first to the second. This is a proved
proposition of the paper, not an open question.
-/

namespace OMA.S_arxiv_2604_03718

open Classical in
/-- The zeta matrix of a graph over ℚ(q): the (x, y) entry is q ^ d(x, y), and 0 when y is not
reachable from x (the convention q ^ ∞ = 0). -/
noncomputable def zeta {V : Type*} (G : SimpleGraph V) : Matrix V V (RatFunc ℚ) :=
  Matrix.of fun x y => if G.Reachable x y then RatFunc.X ^ G.dist x y else 0

/-- The magnitude of a finite graph: the sum of all entries of the inverse zeta matrix. -/
noncomputable def magnitude {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    RatFunc ℚ :=
  ∑ x, ∑ y, (zeta G)⁻¹ x y

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) → ∀ g : V,
      magnitude G = (Fintype.card V : RatFunc ℚ) / ∑ x, zeta G g x := by
  sorry

end OMA.S_arxiv_2604_03718
