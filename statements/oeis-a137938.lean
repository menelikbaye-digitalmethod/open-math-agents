import Mathlib

/-!
# A137938: Number of 4-way intersections in the interior of a regular 6n-gon.

Source: https://oeis.org/A137938
Credit: @trnorga

The comment of A137938 (Graeme McRae, Feb 23 2008) states, verbatim:

*I checked the following conjecture up to n=210: An n-gon with n=30k has 5n points where 6 or 7
diagonals meet and no interior point other than the center where more than 7 diagonals meet; If k is
odd, then 6 diagonals meet in each of 4n points and 7 diagonals meet in each of n points; If k is
even, then no groups of exactly 6 diagonals meet in a point, while exactly 7 diagonals meet in each
of 5n points (all points interior excluding the center).*

`main` is that conjecture, stated for the regular 30k-gon inscribed in the unit circle.

## Formalisation choices

* A vertex of the regular `n`-gon is `vert n k = exp (2 * pi * I * k / n)`; the centre is `0`.
* A diagonal of the polygon is a pair `(i, j)` of vertices with `i + 1 < j`, excluding the pair
  `(0, n - 1)` whose segment is a side of the polygon.  The pair `(i, j)` is ordered, so every
  diagonal is counted exactly once.
* `pts n` is the set of interior intersection points of the diagonals, taken as the image of the set
  of quadruples `a < b < c < d` of vertices under the crossing point of the chords `(a, c)` and
  `(b, d)`.  Every point in the interior of the polygon where two diagonals meet arises from exactly
  such a quadruple (its four endpoints, in cyclic order), so the image is the set of all interior
  intersection points, with repetitions removed by `Finset.image`.
* `mult n p` counts the diagonals whose *line* passes through `p`.  For `p` in the interior of a
  convex polygon a line through two vertices meets the polygon exactly in the segment between them,
  so on `pts n` this is the number of diagonals passing through `p`; this is the reading used in the
  conjecture, which only speaks about interior points.
* `count6` and `count7` count the points of `pts n` at which exactly 6, respectively exactly 7,
  diagonals meet.  The source's `5n points where 6 or 7 diagonals meet` is `count6 + count7 = 5 * n`.

All four claims of the comment are kept: the total `5n`, the two parity cases, and the bound `<= 7`
away from the centre.  Nothing is weakened, no range is shortened.
-/

namespace OMA.S_oeis_a137938

/-- The `k`-th vertex of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vert (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / (n : ℂ))

/-- The intersection point of the lines through `A`, `C` and through `B`, `D`: the point
`A + t * (C - A)` where `t = -im ((A - B) * star (D - B)) / im ((C - A) * star (D - B))`. -/
noncomputable def chordMeet (A B C D : ℂ) : ℂ :=
  A + ((-(((A - B) * star (D - B)).im /
      (((C - A) * star (D - B)).im)) : ℝ) : ℂ) * (C - A)

/-- The crossing point of the chords `(a, c)` and `(b, d)` of the regular `n`-gon. -/
noncomputable def crossPt (n : ℕ) (q : (Fin n × Fin n) × (Fin n × Fin n)) : ℂ :=
  chordMeet (vert n q.1.1) (vert n q.2.2) (vert n q.1.2) (vert n q.2.1)

/-- The interior intersection points of the diagonals of the regular `n`-gon: the image of the
quadruples `a < b < c < d` of vertices under the crossing point of the chords `(a, c)`, `(b, d)`. -/
noncomputable def pts (n : ℕ) : Finset ℂ := by
  classical
  exact (Finset.univ.filter (fun q : (Fin n × Fin n) × (Fin n × Fin n) =>
    ((q.1.1 : ℕ) < (q.1.2 : ℕ) ∧ (q.1.2 : ℕ) < (q.2.1 : ℕ) ∧
      (q.2.1 : ℕ) < (q.2.2 : ℕ)))).image (crossPt n)

/-- `d` is a diagonal of the regular `n`-gon and the point `p` lies on its line. -/
def OnDiag (n : ℕ) (p : ℂ) (d : Fin n × Fin n) : Prop :=
  (d.1 : ℕ) + 1 < (d.2 : ℕ) ∧ ¬ ((d.1 : ℕ) = 0 ∧ (d.2 : ℕ) + 1 = n) ∧
    ((p - vert n d.1) / (vert n d.2 - vert n d.1)).im = 0

/-- The number of diagonals of the regular `n`-gon whose line passes through `p`. -/
noncomputable def mult (n : ℕ) (p : ℂ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter (fun d => OnDiag n p d)).card

/-- The number of interior points of the regular `n`-gon at which exactly 6 diagonals meet. -/
noncomputable def count6 (n : ℕ) : ℕ := by
  classical
  exact ((pts n).filter (fun p => mult n p = 6)).card

/-- The number of interior points of the regular `n`-gon at which exactly 7 diagonals meet. -/
noncomputable def count7 (n : ℕ) : ℕ := by
  classical
  exact ((pts n).filter (fun p => mult n p = 7)).card

theorem main :
    (∀ k : ℕ, 1 ≤ k → count6 (30 * k) + count7 (30 * k) = 5 * (30 * k)) ∧
    (∀ k : ℕ, 1 ≤ k → Odd k → count6 (30 * k) = 4 * (30 * k) ∧
      count7 (30 * k) = 30 * k) ∧
    (∀ k : ℕ, 1 ≤ k → Even k → count6 (30 * k) = 0 ∧
      count7 (30 * k) = 5 * (30 * k)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ p ∈ pts (30 * k), p ≠ 0 → mult (30 * k) p ≤ 7) := by
  sorry

end OMA.S_oeis_a137938
