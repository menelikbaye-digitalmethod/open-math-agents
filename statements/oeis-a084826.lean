import Mathlib

/-!
# OEIS A084826: Best packing of m>1 equal spheres in a cube setting a new density record

Source: https://oeis.org/A084826
Credit: Sudharsan Rajendiran

A084826 lists the numbers `m > 1` such that the best packing of `m` equal spheres in a cube has a
higher density than the best packing of `k` equal spheres in a cube for every `1 < k < m`. The
listed terms are `2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63`; the entry says that the terms
`>= 31` are only conjectures found by numerical experimentation. We state that the listed terms
are exactly the record values `m` with `2 <= m <= 63`.

Conventions: `r m` is the largest radius such that `m` balls of that radius with disjoint
interiors fit in the unit cube `[0,1]^3`, i.e. centres `c : Fin m → EuclideanSpace ℝ (Fin 3)` with
every coordinate in `[r, 1 - r]` and `2 r ≤ dist (c i) (c j)` for `i ≠ j` (taken as a supremum over
`0 < r`). The density of the best packing is `m * (4/3) π r(m)^3` (the volume fraction of the unit
cube). A record is a strict improvement over all `k` with `2 <= k < m`.
-/

namespace OMA.S_oeis_a084826

/-- `m` balls of radius `r` with disjoint interiors fit in the unit cube. -/
def Fits (m : ℕ) (r : ℝ) : Prop :=
  ∃ c : Fin m → EuclideanSpace ℝ (Fin 3),
    (∀ i t, r ≤ c i t ∧ c i t ≤ 1 - r) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)

/-- The largest radius of `m` equal balls packable in the unit cube. -/
noncomputable def rad (m : ℕ) : ℝ := sSup {r : ℝ | 0 < r ∧ Fits m r}

/-- The density of the best packing of `m` equal balls in the unit cube. -/
noncomputable def density (m : ℕ) : ℝ := m * (4 / 3 * Real.pi * rad m ^ 3)

/-- `m > 1` sets a new density record. -/
def IsRecord (m : ℕ) : Prop := 2 ≤ m ∧ ∀ k, 2 ≤ k → k < m → density k < density m

theorem main : ∀ m : ℕ, m ≤ 63 →
    (IsRecord m ↔ m ∈ ({2, 3, 4, 6, 7, 8, 31, 32, 48, 60, 61, 62, 63} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a084826
