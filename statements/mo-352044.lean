import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Integer maximizers for rectangular tile layouts

Source: https://mathoverflow.net/questions/352044
Credit: @davidNbreslauer

The n tiles are labelled, so repeated shapes are allowed. Each can be turned
through a right angle. A rectangular tiling has its sides parallel to the outer
sides: a line across an interior shared edge gives the same pair of directions
on either side, and a path avoiding the finitely many tile vertices connects
every tile to a boundary tile.

Cut along all tile-edge coordinates. Each tile occupies consecutive columns and
rows, and each elementary grid cell must belong to exactly one tile. Each axis
uses at most 2n edge coordinates. Additional interior cuts permit the fixed
grid with 2n+1 gaps used below, independently in the two axes. Layouts are
identified by their numerical outer perimeter. In particular a global quarter
turn of the layout gives the same perimeter.

The finite program chooses a family of diagrams and tests simultaneous
rational linear feasibility. Tile lengths are shared by all diagrams, while
each diagram has its own positive grid gaps. Distinct perimeter tests are finite
disjunctions of strict linear inequalities. Rational linear elimination decides
each test and returns a witness. Scaling the common tile lengths by one
denominator gives a positive integer maximizing set.
-/
namespace OMA.S_mo_352044

noncomputable section

abbrev Tiles (K : Type*) (n : ℕ) := Fin n → K × K
abbrev Gap (n : ℕ) := Fin (2*n+1)
abbrev Diagram (n : ℕ) := Fin n → Bool × (Gap n × Gap n) × (Gap n × Gap n)

def cols {n : ℕ} (g : Diagram n) (i : Fin n) : Finset (Gap n) :=
  Finset.Icc (g i).2.1.1 (g i).2.1.2

def rows {n : ℕ} (g : Diagram n) (i : Fin n) : Finset (Gap n) :=
  Finset.Icc (g i).2.2.1 (g i).2.2.2

def Covers {n : ℕ} (g : Diagram n) : Prop :=
  (∀ i, (cols g i).Nonempty ∧ (rows g i).Nonempty) ∧
  ∀ x y : Gap n, ∃! i : Fin n, x ∈ cols g i ∧ y ∈ rows g i

def Positive {K : Type*} [Zero K] [LT K] {n : ℕ} (T : Tiles K n) : Prop :=
  ∀ i, 0 < (T i).1 ∧ 0 < (T i).2

def tileW {K : Type*} {n : ℕ} (T : Tiles K n) (g : Diagram n) (i : Fin n) : K :=
  if (g i).1 then (T i).2 else (T i).1

def tileH {K : Type*} {n : ℕ} (T : Tiles K n) (g : Diagram n) (i : Fin n) : K :=
  if (g i).1 then (T i).1 else (T i).2

def Fits {K : Type*} [AddCommMonoid K] [LT K] {n : ℕ} (T : Tiles K n) (g : Diagram n)
    (x y : Gap n → K) : Prop :=
  Covers g ∧ (∀ j, 0 < x j ∧ 0 < y j) ∧
    ∀ i, (∑ j ∈ cols g i, x j) = tileW T g i ∧ (∑ j ∈ rows g i, y j) = tileH T g i

/-- Twice the sum of the bottom edge widths and the left edge heights. -/
def rim {K : Type*} [AddCommMonoid K] {n : ℕ} (T : Tiles K n) (g : Diagram n) : K :=
  2 • ((∑ i, if (0 : Gap n) ∈ rows g i then tileW T g i else 0) +
       (∑ i, if (0 : Gap n) ∈ cols g i then tileH T g i else 0))

def perimeters {n : ℕ} (T : Tiles ℝ n) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun g : Diagram n => ∃ x y, Fits T g x y)).image (rim T)

def joint {n : ℕ} (C : Finset (Diagram n)) : Prop :=
  ∃ T : Tiles ℚ n, Positive T ∧ (∀ g ∈ C, ∃ x y, Fits T g x y) ∧ Set.InjOn (rim T) C

def program (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Diagram n)).powerset.filter joint).sup Finset.card

def integerTiles {n : ℕ} (T : Tiles ℕ n) : Tiles ℝ n :=
  fun i => ((T i).1,(T i).2)

theorem main : ∀ n : ℕ, 0<n →
    (∀ (T : Tiles ℝ n) (g : Diagram n) (x y : Gap n → ℝ), Fits T g x y →
      rim T g = 2*((∑ j, x j)+(∑ j, y j))) ∧
    (∃ I : Tiles ℕ n, Positive (integerTiles I) ∧
      (perimeters (integerTiles I)).card = program n ∧
      ∀ T : Tiles ℝ n, Positive T → (perimeters T).card ≤ (perimeters (integerTiles I)).card) ∧
    program n ≤ 4^n := by
  sorry

end
end OMA.S_mo_352044
