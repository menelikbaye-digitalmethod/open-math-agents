import Mathlib

/-!
# OEIS A179790: record minima of positive distances x^9 - y^2

Source: https://oeis.org/A179790
Credit: Sudharsan Rajendiran

A179790 lists records `d` of the positive distance `x^9 - y^2` (`x` a positive nonsquare integer,
`y` an integer), with the corresponding values of `x` in A179791. Artur Jasinski conjectured
(Jul 2010): for any `x ≥ A179791(n)`, the distance `x^9 - y^2` (with `x` not a square) cannot be
less than `A179790(n)`, i.e. the listed records are the minima of all positive distances for `x`
from A179791(n) on.

Conventions: we state the conjecture for each of the 22 listed terms of A179790, paired with the
corresponding terms of A179791 and collected in `records`. Since `y^2 = (-y)^2`, `y` ranges over
`ℕ`; positivity of the distance is `y^2 < x^9`.
-/

namespace OMA.S_oeis_a179790

/-- The 22 pairs `(A179791(n), A179790(n))` from the OEIS data. -/
def records : List (ℕ × ℕ) :=
  [(2, 28),
   (3, 83),
   (5, 1516),
   (6, 3420),
   (8, 5503),
   (13, 30889),
   (22, 75228),
   (23, 776563),
   (27, 2428283),
   (62, 3035356),
   (78, 29901479),
   (147, 68334642),
   (181, 113284785),
   (203, 776887258),
   (233, 1719856432),
   (468, 3353407292),
   (892, 19232010711),
   (1110, 27678166236),
   (1827, 29160146546),
   (3657, 305337557432),
   (3723, 95950163566107),
   (10637, 114852386371373)]

/-- Conjecture: for each listed pair `(x₀, d)`, every nonsquare `x ≥ x₀` and every `y` with
`y^2 < x^9` satisfy `d ≤ x^9 - y^2`. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 9 → p.2 ≤ x ^ 9 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179790
