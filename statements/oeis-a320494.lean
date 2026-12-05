import Mathlib

namespace OMA.S_oeis_a320494

abbrev Point := ℤ × ℤ

/-- The periodic cell for Rémy Sigrist's coordinates for the packing. -/
def cell (p : Point) : Point :=
  ((p.1 - p.2 / 2) % 7, p.2 % 2)

/-- Representatives for forbidden directed steps. The graph also removes
the reverse of each forbidden step. -/
def forbidden (p d : Point) : Prop :=
  (cell p, d) ∈ ([((0, 0), (1, 0)), ((0, 0), (0, 1)), ((1, 0), (-1, 1)),
    ((4, 1), (0, 1)), ((4, 1), (1, 0)), ((5, 1), (-1, 1))] : List (Point × Point))

/-- The vertex-edge graph of the triangular packing in the source program. -/
def packingGraph : SimpleGraph Point :=
  SimpleGraph.fromRel fun p q =>
    let d := q - p
    d ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)] : List Point) ∧
    ¬ forbidden p d ∧ ¬ forbidden q (-d)

/-- Number of vertices at graph distance `n` from the marked vertex B. -/
noncomputable def a (n : ℕ) : ℤ :=
  {p : Point | packingGraph.edist (0, 0) p = n}.ncard

/-- Colin Barker's generating function and recurrence conjectures.
The stated denominator factors as `(1-x^3)(1-x^5)`.
Sources: https://oeis.org/A320494 and https://oeis.org/A320494/a320494.gp.txt -/
theorem main :
    (let x : PowerSeries ℤ := PowerSeries.X
     (1 - x^3) * (1 - x^5) * PowerSeries.mk a =
       1 + 4*x + 11*x^2 + 14*x^3 + 18*x^4 + 16*x^5 + 13*x^6 + 6*x^7 + 3*x^8 - 2*x^9) ∧
    (∀ n : ℕ, 9 < n → a n = a (n - 3) + a (n - 5) - a (n - 8)) := by
  sorry

end OMA.S_oeis_a320494
