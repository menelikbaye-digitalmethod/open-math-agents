import Mathlib

/-!
# OEIS A318268: pairs on the ladder graph with all but 3 pairs joined by an edge

Source: https://oeis.org/A318268 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5).

Entry (offset 0): a(n) is the number of configurations of n indistinguishable pairs placed on the
vertices of the ladder graph P_2 X P_n such that all but 3 such pairs are joined by an edge.
Data: 0, 0, 0, 2, 34, 250, 1234, 4830, 16174, 48444, ...

Formula section (conjecture, Donovan Young): G.f.: x^2*(2*x + 20*x^2 + 46*x^3 + 40*x^4 + 30*x^5 +
4*x^6 + 4*x^7)/(1 - x)^3/(1 - x - x^2)^4 (conjectured).
(Andrew Howroyd, Sep 03 2018, adds that the conjecture is true, by a computer argument.)

Formalization notes:
* The ladder graph P_2 X P_n is the box product `pathGraph 2 □ pathGraph n` on `Fin 2 × Fin n`.
* A configuration of n indistinguishable pairs on its 2n vertices is a partition of the vertex
  set into n blocks of size 2, i.e. a fixed-point-free involution `f` of the vertex set (vertex
  `v` is paired with `f v`). All but 3 pairs being joined by an edge means that exactly 3 pairs
  are not edges of the ladder, i.e. exactly 6 vertices `v` have `f v` not adjacent to `v`. So
  a(n) = 0 for n < 3.
* The g.f. is stated as an identity of formal power series over ℚ with the denominator
  multiplied across: (sum of a(n) X^n) * (1 - X)^3 * (1 - X - X^2)^4 equals the numerator.
-/

namespace OMA.S_oeis_a318268

open Classical in
/-- A318268(n): the number of fixed-point-free involutions `f` of the vertices of the ladder graph
P_2 X P_n (pairings of its 2n vertices into n pairs) such that exactly 3 pairs, i.e. exactly
6 vertices, are not joined by an edge. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {f : Equiv.Perm (Fin 2 × Fin n) //
    (∀ v, f v ≠ v ∧ f (f v) = v) ∧
      (Finset.univ.filter fun v =>
        ¬ (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).Adj v (f v)).card = 6}

open PowerSeries in
/-- Young's conjectured g.f. x^2 (2x + 20x^2 + 46x^3 + 40x^4 + 30x^5 + 4x^6 + 4x^7) /
((1 - x)^3 (1 - x - x^2)^4), with the denominator multiplied across. -/
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * ((1 - X) ^ 3 * (1 - X - X ^ 2) ^ 4) =
      X ^ 2 * (2 * X + 20 * X ^ 2 + 46 * X ^ 3 + 40 * X ^ 4 + 30 * X ^ 5 + 4 * X ^ 6 +
        4 * X ^ 7) := by
  sorry

end OMA.S_oeis_a318268
