import Mathlib

/-!
# OEIS A084824: Maximum number of spheres of diameter one that can be packed in a cube of volume n

Source: https://oeis.org/A084824
Credit: Sudharsan Rajendiran

A084824(n) (offset 1) is the maximum number of spheres of diameter one that can be packed in a cube
of volume `n`, i.e. with edge length `n^(1/3)`. The entry lists the terms
`1, 1, 1, 2, 4, 4, 5, 8, 8, 8, 9, 9, 10, 11, 14, 14, 14, 15, 18, 18, 19, 19, 21, 21, 23, 24, 27,
27, 27, 27, 32, 32, 32, 33` for `n = 1, ..., 34` and says that the higher terms are only conjectures
found by numerical experimentation. The entry does not say where the proven terms end, so we state
that all listed terms are correct (this includes the conjectured higher terms).

Conventions: a packing of `k` spheres of diameter 1 in the cube `[0, e]^3`, `e = n^(1/3)`, is given
by centres `c : Fin k → EuclideanSpace ℝ (Fin 3)` with every coordinate in `[1/2, e - 1/2]` (each
ball lies in the cube) and `1 ≤ dist (c i) (c j)` for `i ≠ j` (disjoint interiors). `a n` is the
supremum of the achievable `k` (the set is bounded, so this is a maximum when it is nonempty).
-/

namespace OMA.S_oeis_a084824

/-- `k` spheres of diameter 1 can be packed in a cube of edge length `e`. -/
def Packable (e : ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 3),
    (∀ i t, 1 / 2 ≤ c i t ∧ c i t ≤ e - 1 / 2) ∧ ∀ i j, i ≠ j → 1 ≤ dist (c i) (c j)

/-- A084824(n): the maximum number of spheres of diameter 1 packable in a cube of volume `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Packable ((n : ℝ) ^ ((1 : ℝ) / 3)) k}

/-- The listed terms A084824(1..34). -/
def data : List ℕ :=
  [1, 1, 1, 2, 4, 4, 5, 8, 8, 8, 9, 9, 10, 11, 14, 14, 14, 15, 18, 18, 19, 19, 21, 21, 23, 24, 27,
    27, 27, 27, 32, 32, 32, 33]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 34 → a n = data.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a084824
