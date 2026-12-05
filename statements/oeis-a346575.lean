import Mathlib

/-!
# OEIS A346575: 6-tuples in {1..n} that are the edge lengths of a tetrahedron

Source: https://oeis.org/A346575
Credit: Sudharsan Rajendiran

A346575(n) is the number of 6-tuples `(a_1, ..., a_6)` with all terms in `{1, ..., n}` such that
there exists a tetrahedron `ABCD` with those edge lengths. The entry states two conjectures:
1. `a(n)/n^6` tends to a limit (estimated by a Monte-Carlo test as `0.338170 +- 0.000017` at
   95% confidence; the formula section says approximately `0.33817`);
2. there is no polynomial formula for `a(n)`.
We state the existence of the limit (not the statistical estimate of its value) and that no
polynomial with rational coefficients agrees with `a(n)` for all `n`, as a conjunction.

Conventions: as the comments of the entry explain (and the example `a(2) = 43` confirms), a tuple
is counted when some arrangement of its six entries on the six edges gives a tetrahedron, i.e.
there are four affinely independent points of Euclidean 3-space and a permutation `σ` of the six
positions such that the edges `AB, AC, AD, BC, BD, CD` have lengths `a_σ(1), ..., a_σ(6)`.
-/

namespace OMA.S_oeis_a346575

/-- The six edges `AB, AC, AD, BC, BD, CD` of a tetrahedron with vertices `0, 1, 2, 3`. -/
def edge : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The tuple `v` is, in some arrangement, the list of edge lengths of a (non-degenerate)
tetrahedron in Euclidean 3-space. -/
def IsTetra (v : Fin 6 → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 6), ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 3),
    AffineIndependent ℝ P ∧ ∀ e : Fin 6, dist (P (edge e).1) (P (edge e).2) = (v (σ e) : ℝ)

open Classical in
/-- A346575(n): the number of 6-tuples with entries in `{1, ..., n}` that are the edge lengths
of a tetrahedron. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra).card

theorem main :
    (∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 6) Filter.atTop (nhds c)) ∧
      ¬ ∃ p : Polynomial ℚ, ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ) := by
  sorry

end OMA.S_oeis_a346575
