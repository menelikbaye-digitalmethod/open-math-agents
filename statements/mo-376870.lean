import Mathlib

/-!
# Isoperimetric Mondrian dissections

Source: https://mathoverflow.net/questions/376870

Question (MathOverflow 376870, variant of the Mondrian problem). Find sets of rectangles, all with the
same perimeter but pairwise non-congruent, with integer side lengths, which together form a big
rectangle. For `7`, `8` and `9` tiles such dissections were found (e.g. seven tiles forming a `24 × 18`
rectangle). The question asks: *are there rectangles which can be cut into less than `7` or more than `9`
isoperimetric and non-congruent tiles with all dimensions integers?*

`main` states that the answer is yes.

Translation choices:
* A tile is a quadruple `(x, y, w, h)`: an axis-parallel `w × h` rectangle whose lower-left corner is
  the lattice point `(x, y)`. The big `W × H` rectangle is cut into the tiles when every unit cell
  `[i, i+1] × [j, j+1]` (`i < W`, `j < H`) lies in exactly one tile and every tile lies inside the big
  rectangle. (Asking for lattice-point corners only makes the dissection more special.)
* Non-congruent: two tiles are congruent iff their side lengths agree as unordered pairs.
* Isoperimetric: all tiles have the same `w + h`.
* The number of tiles is `< 7` or `> 9`; a single tile (the rectangle itself, no cut at all) is excluded.
-/

namespace OMA.S_mo_376870

/-- Tile `t = (x, y, w, h)` contains the unit cell with lower-left corner `(i, j)`. -/
def Covers (t : ℕ × ℕ × ℕ × ℕ) (i j : ℕ) : Prop :=
  t.1 ≤ i ∧ i < t.1 + t.2.2.1 ∧ t.2.1 ≤ j ∧ j < t.2.1 + t.2.2.2

instance (t : ℕ × ℕ × ℕ × ℕ) (i j : ℕ) : Decidable (Covers t i j) := by
  unfold Covers; infer_instance

/-- The tiles `T` cut the `W × H` rectangle: each tile is a nondegenerate rectangle inside it and every
unit cell of it lies in exactly one tile. -/
def IsDissection (W H : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  (∀ t ∈ T, 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧ t.1 + t.2.2.1 ≤ W ∧ t.2.1 + t.2.2.2 ≤ H) ∧
  ∀ i < W, ∀ j < H, (T.filter fun t => decide (Covers t i j)).length = 1

/-- Two tiles are congruent iff their side lengths agree up to order. -/
def TileCongruent (t u : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (t.2.2.1 = u.2.2.1 ∧ t.2.2.2 = u.2.2.2) ∨ (t.2.2.1 = u.2.2.2 ∧ t.2.2.2 = u.2.2.1)

/-- Some rectangle with integer sides is cut into pairwise non-congruent integer-sided tiles of equal
perimeter, the number of tiles being at least `2` and less than `7` or more than `9`. -/
theorem main : ∃ (W H : ℕ) (T : List (ℕ × ℕ × ℕ × ℕ)), IsDissection W H T ∧
    T.Pairwise (fun t u => ¬ TileCongruent t u) ∧
    (∀ t ∈ T, ∀ u ∈ T, t.2.2.1 + t.2.2.2 = u.2.2.1 + u.2.2.2) ∧
    2 ≤ T.length ∧ (T.length < 7 ∨ 9 < T.length) := by
  sorry

end OMA.S_mo_376870
