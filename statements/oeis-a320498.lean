import Mathlib

namespace OMA.S_oeis_a320498

abbrev Point := ℤ × ℤ

/-- The periodic cell in Rémy Sigrist's coordinates for the packing. -/
def cell (p : Point) : Point :=
  ((p.1 - 2 * (p.2 / 4)) % 14, p.2 % 4)

/-- The construction omits these hexagon centers from the vertex-edge graph. -/
def isHexagonCenter (p : Point) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1

/-- Representatives for forbidden directed steps. Their reverses are also omitted. -/
def forbidden (p d : Point) : Prop :=
  (cell p, d) ∈ ([((1, 0), (1, 0)), ((2, 0), (0, 1)), ((2, 1), (-1, 1)),
    ((1, 2), (-1, 0)), ((0, 2), (0, -1)), ((0, 1), (1, -1)),
    ((6, 0), (1, 0)), ((9, 2), (1, 0)), ((10, 2), (0, 1)),
    ((10, 3), (-1, 1)), ((9, 2), (-1, 1)), ((8, 3), (0, 1))] : List (Point × Point))

def packingGraph : SimpleGraph Point :=
  SimpleGraph.fromRel fun p q =>
    let d := q - p
    d ∈ ([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : List Point) ∧
    ¬ isHexagonCenter p ∧ ¬ isHexagonCenter q ∧ ¬ forbidden p d ∧ ¬ forbidden q (-d)

/-- The marked vertex D is `(-1, 0)` in the program's coordinate key, in
agreement with the published term table. -/
noncomputable def a (n : ℕ) : ℤ :=
  {p : Point | packingGraph.edist (-1, 0) p = n}.ncard

/-- Colin Barker's generating function and recurrence conjectures for the
hexagonal packing rooted at D.
Sources: https://oeis.org/A320498 and https://oeis.org/A320498/a320498.gp.txt -/
theorem main :
    (let x : PowerSeries ℤ := PowerSeries.X
     (1 - x + x^2 - x^3 + x^4 - x^5 - x^16 + x^17 - x^18 + x^19 - x^20 + x^21) *
       PowerSeries.mk a =
       1 + 3*x + 5*x^2 + 7*x^3 + 6*x^4 + 11*x^5 + 11*x^6 + 13*x^7 +
       11*x^8 + 12*x^9 + 12*x^10 + 13*x^11 + 12*x^12 + 12*x^13 + 9*x^14 +
       13*x^15 + 11*x^16 + 12*x^17 + 4*x^18 + 6*x^19 + 3*x^20 + 4*x^21 -
       x^22 + x^23 - 2*x^24) ∧
    (∀ n : ℕ, 24 < n → a n = a (n - 1) - a (n - 2) + a (n - 3) -
      a (n - 4) + a (n - 5) + a (n - 16) - a (n - 17) +
      a (n - 18) - a (n - 19) + a (n - 20) - a (n - 21)) := by
  sorry

end OMA.S_oeis_a320498
