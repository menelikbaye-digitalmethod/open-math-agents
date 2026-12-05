import Mathlib

/-!
# A248833: The curvature of touching circles inscribed in a special way in the larger segment of circle of radius 1/6 divided by a chord of length sqrt(8/75).

Source: https://oeis.org/A248833

The sequence is due to Kival Ngaokrajang. Its comment, quoted verbatim:
Refer to comment of A092387. Consider a circle C of radius 1/6 (in some length units) with a
chord of length sqrt(8/75). This has been chosen such that the larger sagitta has length 1/5. The
input, besides the circle C, is the circle C_0 with radius R_0 = 1/10, touching the chord and
circle C. The following sequence of circles C_n with radii R_n, n >= 1, is obtained from the
conditions that C_n touches (i) the circle C, (ii) the chord and (iii) the circle C_(n-1). The
curvature of the n-th circle, C_n = 1/R_n, n >= 0, is conjectured to be a(n). If one considers
the curvature of touching circles inscribed in the smaller segment (sagitta length 2/15), the
sequence would be A248834. See an illustration given in the link.

The conjecture is that the curvature 1/R_n of the n-th circle is a(n), the n-th term
10, 25, 160, 1225, 9610, ... of the data. To pin down every term, the entry gives (Colin Barker,
Oct 15 2014): a(n) = 9*a(n-1) - 9*a(n-2) + a(n-3), and
G.f.: -5*(5*x^2-13*x+2) / ((x-1)*(x^2-8*x+1)).
The statement below says that such a chain of circles exists and that, for every such chain, the
curvatures 1/R n satisfy both of these formulas; the g.f. determines every term, so it says that
the curvature of the n-th circle is the n-th term of the sequence, as the comment conjectures
(this is the same form as the statement of the sibling entry A247335).

Formalization notes:
* Coordinates. A circle of radius 1/6 with a chord of length sqrt(8/75) is unique up to
  congruence, and congruences preserve tangency and radii. We fix C with center (0, 1/30) and
  radius 1/6, and the chord on the line y = 0 from (-sqrt(2/75), 0) to (sqrt(2/75), 0):
  2/75 + (1/30)^2 = (1/6)^2. The larger segment is the part of the disk with y ≥ 0 (sagitta
  1/30 + 1/6 = 1/5, as in the entry; the smaller one has sagitta 1/6 - 1/30 = 2/15).
* The circle C_n has center (u n, v n) and radius R n > 0, for every n ≥ 0 (offset 0), and
  R 0 = 1/10.
* `Inscribed`: C_n lies in the larger segment, touches the chord and touches C. Touching the
  chord from the side of the larger segment means being tangent to the line y = 0 from above,
  v n = R n, at the point (u n, 0), which must lie on the chord: u n ^ 2 ≤ 2/75, that is
  -sqrt(2/75) ≤ u n ≤ sqrt(2/75). Touching C from inside means that the distance of the centers
  is 1/6 - R n: R n ≤ 1/6 and u n ^ 2 + (v n - 1/30) ^ 2 = (1/6 - R n) ^ 2. The title's
  inscribed in the larger segment applies to every circle, C_0 included (C_0 is then forced to
  have center (0, 1/10)).
* `Touch`: C_(n+1) touches C_n, i.e. the two circles are different and tangent, externally
  (distance of the centers R n + R (n+1)) or internally (distance |R n - R (n+1)|); distances
  are compared through their squares.
* The chain goes on: C_(n+2) differs from C_n. Given C_(n+1), exactly two circles satisfy (i),
  (ii) and (iii), namely C_n and the next circle of the chain; without this condition the
  sequence could go back and forth between two circles. For n = 0 there are two choices for C_1,
  mirror images of each other, with the same radius.
* a(n) is the curvature 1/R n. Barker's recurrence is stated for n ≥ 3 (it uses a(n-3)). The
  g.f. is the ordinary one, Sum_{n>=0} a(n) x^n, stated as an identity of formal power series
  over ℝ with the denominator (x-1)(x^2-8x+1) cleared; this denominator has constant
  coefficient -1, so the identity determines all coefficients.
-/

namespace OMA.S_oeis_a248833

open PowerSeries

/-- The circle with center `(x, y)` and radius `r > 0` lies in the larger segment of the circle
`C` (center `(0, 1/30)`, radius `1/6`) cut off by the chord from `(-sqrt(2/75), 0)` to
`(sqrt(2/75), 0)`, touches the chord (it is tangent to the line `y = 0` from above, at the point
`(x, 0)` of the chord, i.e. `x ^ 2 ≤ 2/75`) and touches `C` (internally: the distance of the
centers is `1/6 - r`). -/
def Inscribed (x y r : ℝ) : Prop :=
  0 < r ∧ y = r ∧ x ^ 2 ≤ 2 / 75 ∧ r ≤ 1 / 6 ∧ x ^ 2 + (y - 1 / 30) ^ 2 = (1 / 6 - r) ^ 2

/-- The circles with center `(x, y)`, radius `r` and with center `(x', y')`, radius `r'` touch:
they are different, and tangent externally (distance of the centers `r + r'`) or internally
(distance of the centers `|r - r'|`). -/
def Touch (x y r x' y' r' : ℝ) : Prop :=
  (x', y', r') ≠ (x, y, r) ∧
    ((x' - x) ^ 2 + (y' - y) ^ 2 = (r + r') ^ 2 ∨ (x' - x) ^ 2 + (y' - y) ^ 2 = (r - r') ^ 2)

/-- The circles `C_n` (center `(u n, v n)`, radius `R n`, `n ≥ 0`) form the chain of the entry:
every `C_n` is inscribed in the larger segment touching the chord and `C`, `R 0 = 1/10`, each
`C_(n+1)` touches `C_n`, and the chain goes on (`C_(n+2)` is not `C_n` again). -/
def IsChain (u v R : ℕ → ℝ) : Prop :=
  (∀ n, Inscribed (u n) (v n) (R n)) ∧ R 0 = 1 / 10 ∧
    (∀ n, Touch (u n) (v n) (R n) (u (n + 1)) (v (n + 1)) (R (n + 1))) ∧
    (∀ n, (u (n + 2), v (n + 2), R (n + 2)) ≠ (u n, v n, R n))

/-- Such a chain exists, and for every such chain the curvatures `a(n) = 1/R n` satisfy Barker's
recurrence `a(n) = 9*a(n-1) - 9*a(n-2) + a(n-3)` (n ≥ 3) and have the generating function
`-5*(5x^2 - 13x + 2)/((x - 1)(x^2 - 8x + 1))`. -/
theorem main :
    (∃ u v R : ℕ → ℝ, IsChain u v R) ∧
    ∀ u v R : ℕ → ℝ, IsChain u v R →
      (∀ n, 3 ≤ n → 1 / R n = 9 * (1 / R (n - 1)) - 9 * (1 / R (n - 2)) + 1 / R (n - 3)) ∧
      PowerSeries.mk (fun n => 1 / R n) * ((X - 1) * (X ^ 2 - 8 * X + 1)) =
        -5 * (5 * X ^ 2 - 13 * X + 2) := by
  sorry

end OMA.S_oeis_a248833
