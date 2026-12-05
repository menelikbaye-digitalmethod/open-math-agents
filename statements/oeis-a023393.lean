import Mathlib

/-!
# OEIS A023393: Maximal number of circles of radius 1 that can be packed in a circle of radius n

Source: https://oeis.org/A023393
Credit: Sudharsan Rajendiran

A023393(n) (offset 0) is the maximal number of circles of radius 1 that can be packed in a circle
of radius `n`. The entry lists the terms `0, 1, 2, 7, 11, 19, 27, 38, 50, 64, 80, 98, 118` for
`n = 0, ..., 12` and says that the terms for `n > 5` are only conjectures supported by extensive
computations. We state that conjecture: `a(6) = 27, a(7) = 38, a(8) = 50, a(9) = 64, a(10) = 80,
a(11) = 98, a(12) = 118`.

Conventions: a packing of `k` unit circles in the circle of radius `n` centred at the origin is
given by centres `c : Fin k → EuclideanSpace ℝ (Fin 2)` with `‖c i‖ + 1 ≤ n` (each unit disk lies in
the big disk) and `2 ≤ dist (c i) (c j)` for `i ≠ j` (disjoint interiors). `a n` is the supremum
of the achievable `k` (the set is nonempty and bounded, so this is a maximum).
-/

namespace OMA.S_oeis_a023393

/-- `k` unit circles can be packed in a circle of radius `r`. -/
def Packable (r : ℝ) (k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ + 1 ≤ r) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- A023393(n): the maximal number of circles of radius 1 packable in a circle of radius `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Packable n k}

theorem main :
    a 6 = 27 ∧ a 7 = 38 ∧ a 8 = 50 ∧ a 9 = 64 ∧ a 10 = 80 ∧ a 11 = 98 ∧ a 12 = 118 := by
  sorry

end OMA.S_oeis_a023393
