import Mathlib

/-!
# OEIS A174386: Smallest possible area for a perfect isosceles right triangled square

Source: https://oeis.org/A174386 (Geoffrey H. Morley, 2010)
Reference: J. D. Skinner II, C. A. B. Smith, and W. T. Tutte, On the Dissection of Rectangles
into Right-Angled Isosceles Triangles, Journal of Combinatorial Theory, Series B 80 (2000),
277-319.

A dissection (tiling) of a square into `n` isosceles right triangles is called *perfect* if no
two triangular tiles have the same size. The *order* of the tiling is the number `n` of tiles.
Following OEIS A174386, each triangular tile is required to have area `m^2` or `m^2 / 2` for
some positive integer `m` (equivalently, leg length `m` or `m * √2`). Under this convention,
the area `A` of any tiled square is a positive integer (of the form `k^2` or `2 * k^2`).

OEIS A174386 defines `a(n)` as the smallest possible area of a perfect isosceles right
triangled square of order `n`, or `0` if no such square exists (which holds for `1 ≤ n ≤ 6`).
The listed terms for `n = 1, ..., 22` are:
  0, 0, 0, 0, 0, 0, 49, 98, 121, 196, 128, 196, 289, 242, 441, 441, 484, 722, 722, 1024, 1156, 1225.
Each non-zero term is realized by a known tiling, but minimality is only conjectured (thought
highly likely to be correct for `n < 18`). This file formalizes the conjecture that these 22
terms are the exact values of `a(1), ..., a(22)`.
-/

namespace OMA.S_oeis_a174386

/-- The point with barycentric-like leg coordinates `(a, b)` in the isosceles right triangle
having right-angle vertex `v`, leg length `s`, and first leg at angle `θ` (with the second leg
at angle `θ + π/2`). -/
noncomputable def triPoint (v : ℝ × ℝ) (s θ a b : ℝ) : ℝ × ℝ :=
  (v.1 + s * (a * Real.cos θ - b * Real.sin θ),
   v.2 + s * (a * Real.sin θ + b * Real.cos θ))

/-- The closed isosceles right triangle with right-angle vertex `v`, leg length `s`, and
orientation angle `θ`. -/
def isoRightTri (v : ℝ × ℝ) (s θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ p = triPoint v s θ a b}

/-- The open interior of the isosceles right triangle with right-angle vertex `v`, leg length
`s`, and orientation angle `θ`. -/
def isoRightTriInterior (v : ℝ × ℝ) (s θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ p = triPoint v s θ a b}

/-- The closed square `[0, √A] × [0, √A]` of area `A`. -/
def areaSquare (A : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) (Real.sqrt A) ∧ p.2 ∈ Set.Icc (0 : ℝ) (Real.sqrt A)}

/-- The OEIS A174386 size condition for a triangular tile of leg length `s`: its area
`s ^ 2 / 2` must equal `m ^ 2` or `m ^ 2 / 2` for some positive integer `m`. -/
def ValidTileLeg (s : ℝ) : Prop :=
  0 < s ∧ ∃ m : ℕ, 0 < m ∧ (s ^ 2 / 2 = (m : ℝ) ^ 2 ∨ s ^ 2 / 2 = (m : ℝ) ^ 2 / 2)

/-- A perfect isosceles right triangled square of order `n` and area `A`: a tiling of the
closed square of area `A` by `n` isosceles right triangles with pairwise disjoint interiors,
pairwise distinct leg lengths (hence pairwise distinct areas), and each tile satisfying
`ValidTileLeg`. -/
def IsPerfectIRTS (n A : ℕ) (v : Fin n → ℝ × ℝ) (s θ : Fin n → ℝ) : Prop :=
  0 < A ∧
  (∀ i, ValidTileLeg (s i)) ∧
  Function.Injective s ∧
  (⋃ i, isoRightTri (v i) (s i) (θ i)) = areaSquare A ∧
  (∀ i j, i ≠ j →
    Disjoint (isoRightTriInterior (v i) (s i) (θ i))
             (isoRightTriInterior (v j) (s j) (θ j)))

/-- OEIS A174386(n): the smallest possible area of a perfect isosceles right triangled square
of order `n`, or `0` if no such square exists (using `sInf ∅ = 0` on `ℕ`). -/
noncomputable def minArea (n : ℕ) : ℕ :=
  sInf {A : ℕ | ∃ (v : Fin n → ℝ × ℝ) (s θ : Fin n → ℝ), IsPerfectIRTS n A v s θ}

/-- The OEIS A174386 conjecture: the listed terms for `n = 1, ..., 22` are the exact minimum
areas of perfect isosceles right triangled squares of order `n` (or `0` when none exists). -/
theorem main :
    minArea 1 = 0 ∧ minArea 2 = 0 ∧ minArea 3 = 0 ∧ minArea 4 = 0 ∧
    minArea 5 = 0 ∧ minArea 6 = 0 ∧ minArea 7 = 49 ∧ minArea 8 = 98 ∧
    minArea 9 = 121 ∧ minArea 10 = 196 ∧ minArea 11 = 128 ∧ minArea 12 = 196 ∧
    minArea 13 = 289 ∧ minArea 14 = 242 ∧ minArea 15 = 441 ∧ minArea 16 = 441 ∧
    minArea 17 = 484 ∧ minArea 18 = 722 ∧ minArea 19 = 722 ∧ minArea 20 = 1024 ∧
    minArea 21 = 1156 ∧ minArea 22 = 1225 := by
  sorry

end OMA.S_oeis_a174386
