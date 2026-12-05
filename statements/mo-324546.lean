import Mathlib

/-!
# Counting Hasse edges in an interval of Young's lattice

Sam Hopkins asks for a formula for the number of Hasse edges between two
partitions in Young's lattice. Source: https://mathoverflow.net/questions/324546

The bounds are the row lengths of the two partitions, padded with zeros and
listed from top to bottom. The interval consists of all weakly decreasing
row lists within those bounds. Its Hasse edges are defined directly by
componentwise containment and the absence of an intermediate partition.

The first identity counts edges by a row recurrence. The second expresses the same
number as a sum of binomial determinants, one for each possible row of a removable cell.
The matrix entries use the binomial convention from Kreweras, section 2.3.7.1 (1965).
-/

namespace OMA.S_mo_324546

/-- Bounds for an interval between two partitions, allowing trailing zero rows. -/
def IsYoungInterval (bs : List (ℕ × ℕ)) : Prop :=
  (bs.map Prod.fst).Pairwise (fun i j => j ≤ i) ∧
    (bs.map Prod.snd).Pairwise (fun i j => j ≤ i) ∧ ∀ b ∈ bs, b.1 ≤ b.2

/-- The partitions in the interval with a specified first row length.
The extra empty row has length zero. -/
def rowShapes : List (ℕ × ℕ) → ℕ → Finset (List ℕ)
  | [], j => if j = 0 then {[]} else ∅
  | (lo, hi) :: bs, j =>
    if lo ≤ j ∧ j ≤ hi then
      (Finset.range (j + 1)).biUnion fun q => (rowShapes bs q).image (List.cons j)
    else ∅

def heights (bs : List (ℕ × ℕ)) : Finset ℕ :=
  Finset.range ((bs.headD (0, 0)).2 + 1)

def intervalRows (bs : List (ℕ × ℕ)) : Finset (List ℕ) :=
  (heights bs).biUnion (rowShapes bs)

/-- Containment of diagrams by comparison of row lengths, padded by zeros. -/
def rowLE (x y : List ℕ) : Prop := ∀ i : ℕ, x.getD i 0 ≤ y.getD i 0

/-- For two interval elements, the first is covered by the second. -/
def IsHasseEdge (bs : List (ℕ × ℕ)) (x y : List ℕ) : Prop :=
  x ≠ y ∧ rowLE x y ∧
    ∀ z ∈ intervalRows bs, rowLE x z → rowLE z y → z = x ∨ z = y

noncomputable def edgeCount (bs : List (ℕ × ℕ)) : ℕ := by
  classical
  exact (((intervalRows bs) ×ˢ (intervalRows bs)).filter
    (fun e => IsHasseEdge bs e.1 e.2)).card

/-- Number of removable cells of a partition that lie above the lower bounds. -/
def removableCount : List (ℕ × ℕ) → List ℕ → ℕ
  | (lo, _) :: bs, j :: xs =>
    (if lo < j ∧ xs.headD 0 < j then 1 else 0) + removableCount bs xs
  | _, _ => 0

/-- Numerical recurrence for one row of the interval and one first row length. -/
def rowDP : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], j => if j = 0 then (1, 0) else (0, 0)
  | (lo, hi) :: bs, j =>
    if lo ≤ j ∧ j ≤ hi then
      (∑ q ∈ Finset.range (j + 1), (rowDP bs q).1,
        ∑ q ∈ Finset.range (j + 1),
          ((rowDP bs q).2 + if lo < j ∧ q < j then (rowDP bs q).1 else 0))
    else (0, 0)

/-- Bounds after removing the height-(i+1) column of a diagram with a corner in row i. -/
def shiftBound (pivot : ℕ × ℕ) (i t : ℕ) (b : ℕ × ℕ) : ℕ × ℕ :=
  if t ≤ i then (max pivot.1 (b.1 - 1), b.2 - 1)
  else (b.1, min (pivot.2 - 1) b.2)

/-- Canonical lower and upper partitions of the interval for the marked row. -/
def shiftBounds (bs : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun t : Fin bs.length =>
    shiftBound (bs.getD i (0, 0)) i t.val (bs.getD t.val (0, 0))

/-- Binomial-coefficient matrix of the Kreweras determinant for a skew shape. -/
def krewerasMatrix (bs : List (ℕ × ℕ)) : Matrix (Fin bs.length) (Fin bs.length) ℤ :=
  fun i j => if j.val ≤ i.val + 1 then
    (((bs.get i).2 + 1 - (bs.get j).1).choose (i.val + 1 - j.val) : ℤ) else 0

theorem main : ∀ bs : List (ℕ × ℕ), IsYoungInterval bs →
    (edgeCount bs = ∑ j ∈ heights bs, (rowDP bs j).2) ∧
    (edgeCount bs : ℤ) =
      ∑ i ∈ (Finset.range bs.length).filter
        (fun i => (bs.getD i (0, 0)).1 < (bs.getD i (0, 0)).2),
        (krewerasMatrix (shiftBounds bs i)).det := by
  sorry

end OMA.S_mo_324546
