import Mathlib

/-!
# OEIS A084827: Maximum number of spheres of volume one that can be packed in a sphere of volume n

Source: https://oeis.org/A084827
Credit: Sudharsan Rajendiran

A084827(n) (offset 1) is the maximum number of spheres of volume one that can be packed in a sphere
of volume `n`. The entry lists the terms for `n = 1, ..., 85` and says that the higher terms are
only conjectures derived from numerical results. The entry does not say where the proven terms
end, so we state that all 85 listed terms are correct (this includes the conjectured higher terms).

Conventions: by scaling, packing balls of volume 1 in a ball of volume `n` is the same as packing
unit balls in a ball of radius `n^(1/3)`. A packing of `k` unit balls in the ball of radius `R`
centred at the origin is given by centres `c : Fin k → EuclideanSpace ℝ (Fin 3)` with
`‖c i‖ + 1 ≤ R` (each ball lies in the big ball) and `2 ≤ dist (c i) (c j)` for `i ≠ j` (disjoint
interiors). `a n` is the supremum of the achievable `k` (the set is bounded, so this is a maximum
when it is nonempty).
-/

namespace OMA.S_oeis_a084827

/-- `k` unit balls can be packed in a ball of radius `R`. -/
def Packable (R : ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 3),
    (∀ i, ‖c i‖ + 1 ≤ R) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- A084827(n): the maximum number of balls of volume 1 packable in a ball of volume `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Packable ((n : ℝ) ^ ((1 : ℝ) / 3)) k}

/-- The listed terms A084827(1..85). -/
def data : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 6, 6, 6, 7, 8, 8, 9, 9, 10, 10, 12, 12, 13, 13, 13,
    14, 14, 15, 15, 16, 16, 17, 18, 18, 19, 19, 19, 20, 21, 21, 21, 22, 22, 23, 23, 23, 25, 25, 26,
    26, 26, 27, 28, 28, 29, 29, 30, 31, 31, 32, 33, 33, 34, 34, 35, 36, 36, 38, 38, 38, 38, 39, 39,
    40, 40, 42, 42, 42, 43, 43, 44]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 85 → a n = data.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a084827
