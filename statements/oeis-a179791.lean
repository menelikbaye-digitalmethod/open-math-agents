import Mathlib

/-!
# OEIS A179791: Values x for records of the minima of the positive distance d between the ninth power of x and the square of y

Source: https://oeis.org/A179791

Conjecture in the entry (Artur Jasinski): for any positive number x >= A179791(n), the distance d
between the ninth power of x and the square of any y (x not a square, y not a ninth power)
cannot be less than A179790(n). Here d = x^9 - y^2 > 0; the record distances are A179790, their x
values A179791 and their y values A179792.

Conventions (as in the merged statements of the same family, e.g. statements/oeis-a179812.lean):
the conjecture is stated for each of the first 22 pairs (A179791(n), A179790(n)), n = 1..22, for which
the b-file of A179790 gives the distance; they are collected in `records`. Since y^2 = (-y)^2, y
ranges over the natural numbers, and positivity of the distance is y^2 < x^9. We checked that
A179790(n) = x^9 - isqrt(x^9)^2 at x = A179791(n) for every listed pair.
-/

namespace OMA.S_oeis_a179791

/-- The first 22 pairs (A179791(n), A179790(n)) from the OEIS b-files. -/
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

/-- Conjecture: for each listed pair (x0, d), every nonsquare x >= x0 and every y with
y^2 < x^9 satisfy d <= x^9 - y^2. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 9 → p.2 ≤ x ^ 9 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179791
