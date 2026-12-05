import Mathlib

/-!
# Proof verification upper bound on the Mondrian Art Problem

Source: https://math.stackexchange.com/questions/3398377/proof-verification-upper-bound-on-the-mondrian-art-problem
Credit: @marcusbuffett

The Mondrian Art Problem: dissect a k by k square into at least two pairwise non-congruent
rectangles with integer sides; the defect of the dissection is the largest rectangle area minus
the smallest, and d(k) is the least defect over all such dissections. The asker claims to have
improved the upper bound on d(k) for odd k from k to (5k + 1) / 6, splitting the odd k into the
classes 6n + 1, 6n + 3 and 6n + 5 and giving a dissection for each, and asks whether this is
correct. The claim stated here: d(k) <= (5k + 1) / 6 for every odd k >= 3.

Conventions used in this translation:
* the square is the grid [0, k) x [0, k) of unit cells, and a rectangle with integer sides is
  placed with integer corners, as a product of two intervals of cells; `IsMondrian k D` says that
  the list `D` has at least two rectangles, all with positive sides, that their cell sets are
  pairwise disjoint and together form the square, and that no two of them are congruent
  (equal or swapped side lengths);
* `mondrianDefect k` is the least `d` such that some Mondrian dissection of the k by k square has
  all pairwise area differences at most `d`, which is the least (max area - min area); k >= 3
  because the 1 by 1 square has no such dissection;
* (5k + 1) / 6 is real division, as in the source.
-/

namespace OMA.S_mse_3398377

/-- A rectangle of unit cells: lower left corner `(x, y)`, width `w`, height `h`. -/
structure Rect where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

/-- The cells covered by a rectangle. -/
def Rect.cells (r : Rect) : Finset (ℕ × ℕ) :=
  Finset.Ico r.x (r.x + r.w) ×ˢ Finset.Ico r.y (r.y + r.h)

/-- The area of a rectangle. -/
def Rect.area (r : Rect) : ℕ := r.w * r.h

/-- Two rectangles are congruent when their side lengths agree, possibly after a rotation. -/
def Rect.Congruent (r s : Rect) : Prop :=
  (r.w = s.w ∧ r.h = s.h) ∨ (r.w = s.h ∧ r.h = s.w)

/-- `D` is a dissection of the `k` by `k` square into at least two pairwise non-congruent
rectangles with integer sides. -/
def IsMondrian (k : ℕ) (D : List Rect) : Prop :=
  2 ≤ D.length ∧
  (∀ r ∈ D, 0 < r.w ∧ 0 < r.h) ∧
  D.Pairwise (fun r s => Disjoint r.cells s.cells ∧ ¬ r.Congruent s) ∧
  ∀ p : ℕ × ℕ, p ∈ Finset.range k ×ˢ Finset.range k ↔ ∃ r ∈ D, p ∈ r.cells

/-- The Mondrian defect `d(k)`: the least spread of rectangle areas over all Mondrian dissections
of the `k` by `k` square. -/
noncomputable def mondrianDefect (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ D : List Rect, IsMondrian k D ∧ ∀ r ∈ D, ∀ s ∈ D, r.area ≤ s.area + d}

/-- For every odd `k ≥ 3`, `d(k) ≤ (5k + 1) / 6`. -/
theorem main : ∀ k : ℕ, Odd k → 3 ≤ k → (mondrianDefect k : ℝ) ≤ (5 * k + 1) / 6 := by
  sorry

end OMA.S_mse_3398377
