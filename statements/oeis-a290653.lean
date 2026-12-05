import Mathlib

/-!
# OEIS A290653: Tutte's conjecture on the smallest perfect triangle dissection

Source: https://oeis.org/A290653
A290653 (offset 15, terms 2, 2, 6, 23, 64, 181) is the number of perfect dissections of
equilateral triangles into `n` equilateral triangles with integer sides. The entry says that a
perfect dissection has no two triangles of the same side, with triangles of different orientation
counted separately, and that "The computation by A. Drápal and C. Hämäläinen proves Tutte's
conjecture that the smallest perfect dissection has size 15" (W. T. Tutte, Proc. Cambridge
Philos. Soc. 44 (1948); A. Drápal and C. Hämäläinen, arXiv:0910.5199, 2009-2010). The conjecture
has been proved by that computation; it is stated here as the entry gives it.

Conventions. The plane is `EuclideanSpace ℝ (Fin 2)`. A closed equilateral triangle of side
`s > 0` is the convex hull of three points at pairwise distance `s`. A dissection of an
equilateral triangle `S` into `n` triangles (the size of the dissection) is a family
`T : Fin n → Set Plane` of closed equilateral triangles with union `S` and pairwise disjoint
interiors (the paper's "nonoverlapping" triangles). As in the entry's title, every `T i` has a
positive integer side; the side of `S` is left arbitrary. The paper notes that any dissection can
be rescaled to integer sides. For the perfectness condition, Drápal and Hämäläinen count "up- and
down-oriented triangles as different": an up-triangle and a down-triangle of the same side are
not congruent. In a dissection every side of every tile is parallel to a side of `S` (paper,
§2). So two tiles have the same side and the same orientation exactly when one is a translate of
the other, and a dissection is perfect when no tile is a translate of a different tile. The paper
assumes dissections are nontrivial (`S` itself, a single triangle, does not count), so `n ≥ 2`.
No equilateral triangle has a dissection into 2 or 3 triangles, so this agrees with the paper's
"at least four". `main` says that 15 is the least `n ≥ 2` for which some equilateral triangle has
a perfect dissection into `n` triangles: one exists for `n = 15`, and none for `2 ≤ n ≤ 14`. The
counting up to the six symmetries of the triangle, which gives the terms, does not enter. Check:
a search over lattice dissections reproduces the paper's numbers of dissections of sizes 4 to 10
up to symmetry (1, 0, 1, 2, 3, 9, 23). It also finds two non-isomorphic perfect dissections of
size 15, both of a triangle of side 39, matching `a(15) = 2`. Each has an up- and a down-triangle
of side 2.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a290653

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `T` is a closed equilateral triangle with side length `s > 0`. -/
def IsEquilateralTriangle (s : ℝ) (T : Set Plane) : Prop :=
  0 < s ∧ ∃ p q r : Plane, dist p q = s ∧ dist q r = s ∧ dist r p = s ∧
    T = convexHull ℝ {p, q, r}

/-- Some equilateral triangle `S` has a perfect dissection into `n` equilateral triangles
`T 0, ..., T (n - 1)` with integer sides: their union is `S`, their interiors are pairwise
disjoint, and no `T j` is a translate of a different `T i`. -/
def HasPerfectDissection (n : ℕ) : Prop :=
  ∃ (L : ℝ) (S : Set Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane),
    IsEquilateralTriangle L S ∧
    (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
    (⋃ i, T i) = S ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)

/-- Tutte's conjecture (proved by Drápal and Hämäläinen): the smallest nontrivial perfect
dissection of an equilateral triangle into equilateral triangles has size 15. -/
theorem main : IsLeast {n : ℕ | 2 ≤ n ∧ HasPerfectDissection n} 15 := by
  sorry

end OMA.S_oeis_a290653
