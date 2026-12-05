import Mathlib

/-!
# OEIS A318269: pairs on the ladder graph with all but 4 pairs joined by an edge

Source: https://oeis.org/A318269
Credit: Sudharsan Rajendiran

A318269(n) (offset 0) is the number of configurations of `n` indistinguishable pairs placed on the
vertices of the ladder graph `P_2 X P_n` such that all but 4 pairs are joined by an edge. The g.f.
`x^2 (5x^10 + 10x^9 + 93x^8 + 230x^7 + 502x^6 + 612x^5 + 447x^4 + 158x^3 + 21x^2)/((1 - x)^4 (1 - x - x^2)^5)`
was conjectured (Donovan Young, 2018; later confirmed by Andrew Howroyd, see A318268). We state it
as an identity of formal power series over `ℚ` with the denominator multiplied across.

Conventions: the ladder graph is `pathGraph 2 □ pathGraph n` on `Fin 2 × Fin n`. A configuration
of `n` pairs on its `2n` vertices is a fixed-point-free involution `f` of the vertex set (each vertex
is paired with `f v`). All but 4 pairs being joined by an edge means exactly 8 vertices `v` have
`f v` not adjacent to `v` (so `a n = 0` for `n < 4`).
-/

namespace OMA.S_oeis_a318269

open Classical in
/-- A318269(n): the number of fixed-point-free involutions `f` of the vertices of the ladder graph
`P_2 X P_n` (pairings of its `2n` vertices into `n` pairs) such that exactly 4 pairs, i.e. exactly
8 vertices, are not joined by an edge. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {f : Equiv.Perm (Fin 2 × Fin n) //
    (∀ v, f v ≠ v ∧ f (f v) = v) ∧
      (Finset.univ.filter fun v =>
        ¬ (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).Adj v (f v)).card = 8}

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) ^ 4 * (1 - X - X ^ 2) ^ 5) =
      X ^ 2 * (5 * X ^ 10 + 10 * X ^ 9 + 93 * X ^ 8 + 230 * X ^ 7 + 502 * X ^ 6 + 612 * X ^ 5 +
        447 * X ^ 4 + 158 * X ^ 3 + 21 * X ^ 2) := by
  sorry

end OMA.S_oeis_a318269
