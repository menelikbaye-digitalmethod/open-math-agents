import Mathlib

/-!
# OEIS A342843

[Source](https://oeis.org/A342843)

For a fixed number of congruent disks, compare the maximum packing densities across
regular polygonal containers and the circular container. Each container is scaled to
circumradius one. Here 0 denotes the circular container. The conjecture about the
optimal containers says that for all sufficiently large numbers of disks an equilateral
triangle or regular hexagon attains the best density. The optimal densities are
conjectured to tend to `√3 * π / 6`.
-/

namespace OMA.S_oeis_a342843

open scoped Topology

abbrev Point := ℝ × ℝ

def distSq (x y : Point) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

noncomputable def vertex (m : ℕ) (j : Fin m) : Point :=
  let angle := 2 * Real.pi * (j.val : ℝ) / (m : ℝ)
  (Real.cos angle, Real.sin angle)

noncomputable def container (m : ℕ) : Set Point :=
  if m = 0 then {p | distSq p (0, 0) ≤ 1}
  else convexHull ℝ (Set.range (vertex m))

noncomputable def containerArea (m : ℕ) : ℝ :=
  if m = 0 then Real.pi
  else (m : ℝ) / 2 * Real.sin (2 * Real.pi / (m : ℝ))

/-- All disks lie in the container and their interiors are disjoint. -/
def IsPacking {n : ℕ} (m : ℕ) (r : ℝ) (centers : Fin n → Point) : Prop :=
  0 < r ∧
    (∀ (i : Fin n) (p : Point), distSq p (centers i) ≤ r ^ 2 → p ∈ container m) ∧
    (∀ i j : Fin n, i ≠ j → 4 * r ^ 2 ≤ distSq (centers i) (centers j))

noncomputable def density (n m : ℕ) (r : ℝ) : ℝ :=
  (n : ℝ) * Real.pi * r ^ 2 / containerArea m

/-- Densities attainable in any regular polygon or in the disk. -/
def attainableDensities (n : ℕ) : Set ℝ :=
  {d | ∃ (m : ℕ) (r : ℝ) (centers : Fin n → Point),
    (m = 0 ∨ 3 ≤ m) ∧ IsPacking m r centers ∧ density n m r = d}

/-- The supremum of the attainable densities. -/
noncomputable def optimalDensity (n : ℕ) : ℝ := sSup (attainableDensities n)

/-- A packing in container `m` attains the maximum among all allowed containers. -/
def IsOptimal (n m : ℕ) : Prop :=
  ∃ (r : ℝ) (centers : Fin n → Point), IsPacking m r centers ∧
    IsGreatest (attainableDensities n) (density n m r)

theorem main :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsOptimal n 3 ∨ IsOptimal n 6) ∧
      Filter.Tendsto optimalDensity Filter.atTop (𝓝 (Real.sqrt 3 * Real.pi / 6)) := by
  sorry

end OMA.S_oeis_a342843
