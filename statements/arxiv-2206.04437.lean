import Mathlib

/-!
# arXiv:2206.04437 — Generating functions for straight polyomino tilings of narrow rectangles

Authors: Mudit Aggarwal and Samrith Ram.

We formalize the main results proved in this paper for every `k ≥ 2`:
1. **Proposition 2.2 (`m = k`)**:
   `(1 - X - X^k) * ∑_{n ≥ 0} h_k(k, n) X^n = 1`.
2. **Theorem 2.8 (`k < m < 2k`)**:
   `((1 - X^k)^k - (m - k + 1) X^k) * ∑_{n ≥ 0} h_k(m, n) X^n = (1 - X^k)^{k - 1}`.
3. **Theorem 2.9 (vertical-tile refinement for `k < m < 2k`)**:
   `((1 - X^k)^k - (m - k + 1) X^k Y^k) * ∑_{n, r ≥ 0} b_k(m, n, r) X^n Y^r = (1 - X^k)^{k - 1}`.
4. **Theorem 3.3 (3D cuboid brick tilings of `m × n × k` with `k × k × 1` bricks for `k < m < 2k`)**:
   `((1 - 2 X^k)^{k - 1} (1 - (m - k + 2) X^k) - (m - k + 1) X^k) * ∑_{n ≥ 0} h̄_k(m, n) X^n = (1 - 2 X^k)^{k - 1}`.
-/

namespace OMA.S_arxiv_2206_04437

open PowerSeries

/-- A `k × 1` straight polyomino tile in the integer grid: either horizontal (`1 × k`)
    or vertical (`k × 1`), anchored at its bottom-left cell `(row, col)`. -/
inductive Tile2D (k : ℕ) where
  | horiz (row col : ℕ) : Tile2D k
  | vert (row col : ℕ) : Tile2D k
  deriving DecidableEq

/-- The set of `k` unit cells covered by a `Tile2D k`. -/
def cells2D (k : ℕ) : Tile2D k → Finset (ℕ × ℕ)
  | .horiz r c => (Finset.range k).image fun d => (r, c + d)
  | .vert r c => (Finset.range k).image fun d => (r + d, c)

/-- Whether a `Tile2D k` is placed vertically. -/
def Tile2D.isVert {k : ℕ} : Tile2D k → Bool
  | .horiz _ _ => false
  | .vert _ _ => true

/-- All candidate `Tile2D k` tiles whose anchor lies in `[0, m) × [0, n)`. -/
def candidateTiles2D (k m n : ℕ) : Finset (Tile2D k) :=
  ((Finset.range m ×ˢ Finset.range n).image fun p => Tile2D.horiz p.1 p.2) ∪
  ((Finset.range m ×ˢ Finset.range n).image fun p => Tile2D.vert p.1 p.2)

/-- Predicate that a finite set `T` of `k × 1` tiles partitions the `m × n` rectangle
    `[0, m) × [0, n)` into pairwise disjoint tiles. -/
def IsTiling2D (k m n : ℕ) (T : Finset (Tile2D k)) : Prop :=
  (T : Set (Tile2D k)).PairwiseDisjoint (cells2D k) ∧
  T.biUnion (cells2D k) = Finset.range m ×ˢ Finset.range n

/-- The finite set of all `k × 1` tilings of an `m × n` rectangle. -/
noncomputable def tilings2D (k m n : ℕ) : Finset (Finset (Tile2D k)) :=
  open scoped Classical in
  (candidateTiles2D k m n).powerset.filter (IsTiling2D k m n)

/-- Number `h_k(m, n)` of tilings of an `m × n` rectangle by `k × 1` tiles. -/
noncomputable def h2D (k m n : ℕ) : ℕ :=
  (tilings2D k m n).card

/-- Number `b_k(m, n, r)` of `k × 1` tilings of an `m × n` rectangle with exactly `r` vertical tiles. -/
noncomputable def b2D (k m n r : ℕ) : ℕ :=
  ((tilings2D k m n).filter fun T => (T.filter fun t => t.isVert).card = r).card

/-- A `k × k × 1` brick in `ℕ³` parallel to one of the three coordinate planes. -/
inductive Brick3D (k : ℕ) where
  | xy (row col z : ℕ) : Brick3D k   -- [row, row+k) × [col, col+k) × {z}
  | xz (row col z : ℕ) : Brick3D k   -- {row} × [col, col+k) × [z, z+k)
  | yz (row col z : ℕ) : Brick3D k   -- [row, row+k) × {col} × [z, z+k)
  deriving DecidableEq

/-- The set of `k²` unit cubes covered by a `Brick3D k`. -/
def cells3D (k : ℕ) : Brick3D k → Finset (ℕ × ℕ × ℕ)
  | .xy r c z => ((Finset.range k ×ˢ Finset.range k).image fun p => (r + p.1, c + p.2, z))
  | .xz r c z => ((Finset.range k ×ˢ Finset.range k).image fun p => (r, c + p.1, z + p.2))
  | .yz r c z => ((Finset.range k ×ˢ Finset.range k).image fun p => (r + p.1, c, z + p.2))

/-- All candidate `Brick3D k` bricks anchored inside `[0, m) × [0, n) × [0, k)`. -/
def candidateBricks3D (k m n : ℕ) : Finset (Brick3D k) :=
  let box := Finset.range m ×ˢ (Finset.range n ×ˢ Finset.range k)
  (box.image fun p => Brick3D.xy p.1 p.2.1 p.2.2) ∪
  (box.image fun p => Brick3D.xz p.1 p.2.1 p.2.2) ∪
  (box.image fun p => Brick3D.yz p.1 p.2.1 p.2.2)

/-- Predicate that a finite set `T` of `k × k × 1` bricks partitions the `m × n × k` cuboid. -/
def IsTiling3D (k m n : ℕ) (T : Finset (Brick3D k)) : Prop :=
  (T : Set (Brick3D k)).PairwiseDisjoint (cells3D k) ∧
  T.biUnion (cells3D k) = Finset.range m ×ˢ (Finset.range n ×ˢ Finset.range k)

/-- The finite set of all `k × k × 1` brick tilings of an `m × n × k` cuboid. -/
noncomputable def tilings3D (k m n : ℕ) : Finset (Finset (Brick3D k)) :=
  open scoped Classical in
  (candidateBricks3D k m n).powerset.filter (IsTiling3D k m n)

/-- Number `h̄_k(m, n)` of tilings of an `m × n × k` cuboid by `k × k × 1` bricks. -/
noncomputable def h3D (k m n : ℕ) : ℕ :=
  (tilings3D k m n).card

theorem main :
    (∀ k : ℕ, 2 ≤ k →
      (1 - X - X ^ k : PowerSeries ℚ) *
        PowerSeries.mk (fun n => (h2D k k n : ℚ)) = 1) ∧
    (∀ k m : ℕ, 2 ≤ k → k < m → m < 2 * k →
      (((1 - X ^ k : PowerSeries ℚ) ^ k) - (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) *
        PowerSeries.mk (fun n => (h2D k m n : ℚ)) = (1 - X ^ k : PowerSeries ℚ) ^ (k - 1)) ∧
    (∀ k m : ℕ, 2 ≤ k → k < m → m < 2 * k →
      (((1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ k) -
        ((C (Polynomial.C ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C Polynomial.X : PowerSeries (Polynomial ℚ)) ^ k)) *
        PowerSeries.mk (fun n =>
          ∑ r ∈ Finset.range (m * n + 1), (b2D k m n r : ℚ) • (Polynomial.X : Polynomial ℚ) ^ r) =
        (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1)) ∧
    (∀ k m : ℕ, 2 ≤ k → k < m → m < 2 * k →
      (((1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
          (1 - (((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)))) -
        (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) *
        PowerSeries.mk (fun n => (h3D k m n : ℚ)) =
        (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1)) := by
  sorry

end OMA.S_arxiv_2206_04437
