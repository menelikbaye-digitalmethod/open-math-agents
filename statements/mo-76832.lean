import Mathlib

/-!
# Minimally 6-connected 3D discrete lines that are convex lattice sets

Source: https://mathoverflow.net/questions/76832
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The question asks whether some kind of 3D discrete line has all of the following properties
(the direction vector is assumed, without loss of generality, to lie in the first octant):
* minimal 6-connectedness: the line is 6-connected, and for every integer `N` exactly one of its
  voxels `(x, y, z)` has `x + y + z = N`;
* well-behaved projections: its projections onto the `xy`, `xz` and `yz` planes are all 4-connected
  2D discrete lines, such as a modified Bresenham algorithm produces;
* convexity: its voxels form a convex lattice set, i.e. the set equals the intersection of `ℤ³`
  with its own convex hull.
`main` states that the answer is yes, in the strong form: for every Euclidean line whose
direction is admissible (see below), whatever its position, there is a discrete line digitizing
that line and having all three properties.

Conventions.
* A voxel is a point of `ℤ³` (`Fin 3 → ℤ`), a pixel a point of `ℤ²`; cell `z` occupies the closed
  unit box `[z, z + 1]`.
* A discrete line digitizes a given Euclidean line `b + ℝ v`: every cell meets the line. (The
  minimality conditions below then force it to run along the whole line.) For a line through lattice
  points several cells of one layer touch it, so a discrete line is a choice among them.
* 6-connected (for voxels) and 4-connected (for pixels): any two cells of the set are joined by a
  path inside the set whose consecutive cells differ by one in exactly one coordinate.
* A 4-connected 2D discrete line with direction `w` in the closed first quadrant, as a modified
  (4-connected) Bresenham algorithm produces, is a standard arithmetic line in the sense of
  Reveillès: for some real `μ`, the pixels `(x, y)` with `μ ≤ w₁ x - w₀ y < μ + w₀ + w₁`, or the
  same set with the other half-open convention `μ < ⋯ ≤ μ + w₀ + w₁`. Standard arithmetic lines
  are the usual model of 4-connected digital straight lines; they advance by one step in `x` or in
  `y` at a time.
* The projection onto a coordinate plane drops one coordinate: dropping `z` gives the `xy`
  projection, and so on. The projection of the discrete line is the image of its voxel set, with
  the projected direction.
* Directions: `v` has nonnegative coordinates and each of the three projected directions is
  nonzero, i.e. at most one coordinate of `v` vanishes. (If two coordinates vanish, the line is
  parallel to a coordinate axis and one projection is a single pixel, not a line.)
* Convex lattice set: a voxel lies in the set iff its point of `ℝ³` lies in the convex hull of the
  points of the set.

Why these readings.
* The source asks for a kind of discrete line, which we read as a discrete line for every
  Euclidean line of an admissible direction (every base point `b`), including lines through lattice
  points, where the choice among touching cells matters. This is stronger than asking for one line
  of each direction, which it implies. This is the case that research on 3D discrete lines from the
  same year treats (for example direction `(2, 3, 5)` through the origin).
* Digitizing means every chosen cell meets the line, not that every cell the line touches is
  chosen: a line through lattice vertices touches several voxels of one layer, which the source's
  minimality condition excludes.
* For 2D lines the source asks for 4-connected discrete lines such as a modified Bresenham
  algorithm produces, so they are the standard arithmetic lines. A weaker reading (any pixel set
  that digitizes a line, is 4-connected and has one pixel per anti-diagonal) would be implied by
  the 3D conditions for every projection, so it would not add the constraint the source intends;
  it would also admit pixel sets that switch between parallel diagonal bands, which no
  Bresenham-type line does.
* Directions parallel to a coordinate axis are excluded: for them one projection degenerates to a
  single pixel. Requiring that projection to be a 2D discrete line would make those directions
  impossible, so they are left out rather than counted as degenerate lines.
-/

namespace OMA.S_mo_76832

/-- The point of `ℝⁿ` of a lattice point. -/
def toReal {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- The closed unit box occupied by the cell `z`. -/
def box {n : ℕ} (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ (z i : ℝ) + 1}

/-- The line through `b` with direction `v`. -/
def line {n : ℕ} (b v : Fin n → ℝ) : Set (Fin n → ℝ) := {x | ∃ t : ℝ, x = b + t • v}

/-- `S` digitizes the line `b + ℝ v`: every cell of `S` meets it. -/
def Digitizes {n : ℕ} (S : Set (Fin n → ℤ)) (b v : Fin n → ℝ) : Prop :=
  ∀ z ∈ S, (box z ∩ line b v).Nonempty

/-- Two cells are adjacent when they differ by one in exactly one coordinate
(6-adjacency of voxels, 4-adjacency of pixels). -/
def Adjacent {n : ℕ} (z w : Fin n → ℤ) : Prop :=
  ∃ i, |z i - w i| = 1 ∧ ∀ j, j ≠ i → z j = w j

/-- Any two cells of `S` are joined by a path of adjacent cells inside `S`. -/
def IsCellConnected {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ Adjacent a c) z w

/-- Exactly one cell of `S` lies on each layer `z₀ + ⋯ + z_{n-1} = N`. -/
def OnePerLayer {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ N : ℤ, ∃! z, z ∈ S ∧ ∑ i, z i = N

/-- A 4-connected 2D discrete line with direction `w` (in the closed first quadrant): a standard
arithmetic line `μ ≤ w₁ x - w₀ y < μ + w₀ + w₁`, with either half-open convention. -/
def IsDiscreteLine2 (T : Set (Fin 2 → ℤ)) (w : Fin 2 → ℝ) : Prop :=
  ∃ μ : ℝ,
    T = {z | μ ≤ w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ∧ w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) < μ + w 0 + w 1} ∨
      T = {z | μ < w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ∧ w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ≤ μ + w 0 + w 1}

/-- Dropping coordinate `k`: the projection onto a coordinate plane. -/
def drop {α : Type} (k : Fin 3) (x : Fin 3 → α) : Fin 2 → α := x ∘ k.succAbove

/-- For every line `b + ℝ v` whose direction lies in the first octant with three nonzero
projections, there is a discrete line digitizing it that is minimally 6-connected, has 4-connected
discrete lines as its three coordinate projections, and is a convex lattice set. -/
theorem main :
    ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → (∀ k : Fin 3, drop k v ≠ 0) → ∀ b : Fin 3 → ℝ,
      ∃ S : Set (Fin 3 → ℤ),
        Digitizes S b v ∧ IsCellConnected S ∧ OnePerLayer S ∧
        (∀ k : Fin 3, IsDiscreteLine2 (drop k '' S) (drop k v)) ∧
        S = {z | toReal z ∈ convexHull ℝ (toReal '' S)} := by
  sorry

end OMA.S_mo_76832
