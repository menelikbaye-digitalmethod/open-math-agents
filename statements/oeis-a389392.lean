import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Finset.Powerset

/-!
# A389392: tiling an equilateral triangle with four distinct trapezoids

Source: https://oeis.org/A389392
Credit: Sean A. Irvine

Coordinates use unit lattice directions at 60 degrees. Each shape is
identified by its long base and leg length. Placements may be translated
and rotated by multiples of 60 degrees. Reflection introduces no further
placements because the trapezoid is isosceles.
-/

namespace OMA.S_oeis_a389392

abbrev Point := ℤ × ℤ
abbrev Shape := ℕ × ℕ

def rotate (p : Point) : Point := (-p.2, p.1 + p.2)

def place (turn : Fin 6) (shift p : Point) : Point :=
  let q := (rotate^[turn.val]) p
  (q.1 + shift.1, q.2 + shift.2)

def corners (shape : Shape) : Fin 4 → Point :=
  ![(0, 0), (shape.1, 0), ((shape.1 : ℤ) - shape.2, shape.2), (0, shape.2)]

def inBoard (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ n

/-- The unit-face centroids, scaled by three. The two orientations have
offsets (1,1) and (2,2) from their lattice cell's scaled origin. -/
def BoardFace (n : ℕ) (p : Point) : Prop :=
  ∃ x y : ℕ, ∃ d : Fin 2,
    p = (3 * (x : ℤ) + d.val + 1, 3 * (y : ℤ) + d.val + 1) ∧ inBoard (3 * n) p

def leftOf (a b p : Point) : Prop :=
  (b.2 - a.2) * (p.1 - a.1) ≤ (b.1 - a.1) * (p.2 - a.2)

/-- The oriented edges test inclusion of a scaled face centroid. All
trapezoid edges lie on lattice lines, so a unit face is never cut. -/
def covers (shape : Shape) (turn : Fin 6) (shift p : Point) : Prop :=
  ∀ i : Fin 4,
    let a := place turn shift (corners shape i)
    let b := place turn shift (corners shape (i + 1))
    leftOf (3 * a.1, 3 * a.2) (3 * b.1, 3 * b.2) p

def tiles (n : ℕ) (shapes : Finset Shape) : Prop :=
  ∃ turn : shapes → Fin 6, ∃ shift : shapes → Point,
    (∀ s i, inBoard n (place (turn s) (shift s) (corners s.val i))) ∧
    ∀ p, BoardFace n p → ∃! s : shapes, covers s.val (turn s) (shift s) p

def shapesUpTo (n : ℕ) : Finset Shape :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    fun s => 0 < s.2 ∧ s.2 < s.1

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (((shapesUpTo n).powersetCard 4).filter (tiles n)).card

/-- The conjectured ordinary generating function, multiplied by its
denominator whose constant coefficient is one. -/
theorem main :
    let x : PowerSeries ℤ := PowerSeries.X
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((x ^ 2 + 1) * (x + 1) ^ 2 * (x ^ 2 + x + 1) ^ 2 * (x - 1) ^ 4) =
    x ^ 5 * (1 + 9 * x + 19 * x ^ 2 + 29 * x ^ 3 + 27 * x ^ 4 +
      14 * x ^ 5 + 3 * x ^ 6 - 6 * x ^ 7) := by
  sorry

end OMA.S_oeis_a389392
