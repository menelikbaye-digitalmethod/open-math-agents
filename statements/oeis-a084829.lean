import Mathlib

/-!
# OEIS A084829: Best packing of m>1 equal spheres in a sphere setting a new density record

Source: https://oeis.org/A084829
Credit: Sudharsan Rajendiran

A084829 lists the numbers `m > 1` such that the best packing of `m` equal spheres in a sphere has a
higher density than the best packing of `k` equal spheres in a sphere for every `1 < k < m`. The
density is the fraction of the volume of the large sphere occupied by the small spheres. The listed
terms are `2, 3, 4, 6, 8, 9, 11, 12, 18, 21, 25, 30, 31, 32, 33, 34, 35, 36, 38, 49, 51, 53, 56, 59,
60, 61`; the entry says that all terms beyond `m = 9` are only conjectures found by numerical
experimentation. We state that the listed terms are exactly the record values `m` with
`2 <= m <= 61`.

Conventions: `r m` is the largest radius such that `m` balls of that radius with disjoint
interiors fit in the closed unit ball, i.e. centres `c : Fin m → EuclideanSpace ℝ (Fin 3)` with
`‖c i‖ + r ≤ 1` and `2 r ≤ dist (c i) (c j)` for `i ≠ j` (taken as a supremum over `0 < r`). The
density of the best packing is `m * r(m)^3` (for 2 spheres it is `2 * (1/2)^3 = 0.25`). A record is
a strict improvement over all `k` with `2 <= k < m`.
-/

namespace OMA.S_oeis_a084829

/-- `m` balls of radius `r` with disjoint interiors fit in the unit ball. -/
def Fits (m : ℕ) (r : ℝ) : Prop :=
  ∃ c : Fin m → EuclideanSpace ℝ (Fin 3),
    (∀ i, ‖c i‖ + r ≤ 1) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)

/-- The largest radius of `m` equal balls packable in the unit ball. -/
noncomputable def rad (m : ℕ) : ℝ := sSup {r : ℝ | 0 < r ∧ Fits m r}

/-- The density of the best packing of `m` equal balls in the unit ball. -/
noncomputable def density (m : ℕ) : ℝ := m * rad m ^ 3

/-- `m > 1` sets a new density record. -/
def IsRecord (m : ℕ) : Prop := 2 ≤ m ∧ ∀ k, 2 ≤ k → k < m → density k < density m

theorem main : ∀ m : ℕ, m ≤ 61 →
    (IsRecord m ↔ m ∈ ({2, 3, 4, 6, 8, 9, 11, 12, 18, 21, 25, 30, 31, 32, 33, 34, 35, 36, 38, 49,
      51, 53, 56, 59, 60, 61} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a084829
