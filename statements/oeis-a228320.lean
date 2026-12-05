import Mathlib

/-!
# A228320: the Hosoya-Wiener polynomial of the Mycielskian of the cycle graph C(n)
Source: https://oeis.org/A228320
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The entry A228320 (Emeric Deutsch, Aug 27 2013; offset 7) is the Wiener index of the graph
obtained by applying Mycielski's construction to the cycle graph C(n). Its formula section records:

  The Hosoya-Wiener polynomial is conjectured to be
  4nt + (1/2)n(n+9)t^2 + n(n-4)t^3 + (1/2)n(n-7)t^4.

Reading of the source:
* Mycielski's construction on a graph G with vertices i gives a graph with a copy v_i and a shadow
  u_i of every vertex and one more vertex w (the apex); v_i ~ v_j and u_i ~ v_j exactly when
  i ~ j in G, and w ~ u_i for every i (West, Introduction to Graph Theory, p. 205, cited in the
  entry). Here v_i is `inl i`, u_i is `inr (inl i)` and w is `inr (inr ())`.
* C(n) is Mathlib's `SimpleGraph.cycleGraph n` on `Fin n`.
* The Hosoya-Wiener polynomial of a connected graph is the sum of t^d(x,y) over all unordered
  pairs {x, y} of distinct vertices, d being the graph distance. Each unordered pair is counted
  twice among the ordered pairs (x, y) with x different from y, so the polynomial is written as
  one half of the sum over those ordered pairs. Its coefficients are taken in the rationals
  because of the halves in the conjectured formula.
* The entry has offset 7, and the formula fails for n = 3, 4, 5, 6 (checked by computer: for
  n = 6 the polynomial is 24t + 45t^2 + 9t^3), so `main` is stated for n >= 7.
-/

namespace OMA.S_oeis_a228320

/-- Mycielski's construction on a graph `G` with vertex type `α`: the vertex `inl i` is the copy of
`i`, `inr (inl i)` is its shadow and `inr (inr ())` is the apex. -/
def mycRel {α : Type} (G : SimpleGraph α) : α ⊕ α ⊕ Unit → α ⊕ α ⊕ Unit → Prop
  | Sum.inl i, Sum.inl j => G.Adj i j
  | Sum.inr (Sum.inl i), Sum.inl j => G.Adj i j
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

/-- The Mycielskian of `G`. -/
def mycielskian {α : Type} (G : SimpleGraph α) : SimpleGraph (α ⊕ α ⊕ Unit) :=
  SimpleGraph.fromRel (mycRel G)

/-- The Hosoya-Wiener polynomial. -/
noncomputable def hosoyaWiener {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Polynomial ℚ :=
  Polynomial.C (1 / 2) * ∑ x : V, ∑ y ∈ Finset.univ.erase x, Polynomial.X ^ G.dist x y

open Polynomial in
theorem main : ∀ n : ℕ, 7 ≤ n →
    hosoyaWiener (mycielskian (SimpleGraph.cycleGraph n)) =
      C (4 * (n : ℚ)) * X + C ((n : ℚ) * (n + 9) / 2) * X ^ 2
        + C ((n : ℚ) * (n - 4)) * X ^ 3 + C ((n : ℚ) * (n - 7) / 2) * X ^ 4 := by
  sorry

end OMA.S_oeis_a228320
