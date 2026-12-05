import Mathlib

/-!
# OEIS A179786: Values y for records of the minima of the positive distance d between the seventh power of x and the square of y

Source: https://oeis.org/A179786

Conjecture in the entry (Artur Jasinski): for any positive number x >= A179785(n), the distance d
between the seventh power of x and the square of any y (x not a square, y not a seventh power)
cannot be less than A179784(n). Here d = x^7 - y^2 > 0; the record distances are A179784, their x
values A179785 and their y values A179786.

Conventions (as in the merged statements of the same family, e.g. statements/oeis-a179812.lean):
the conjecture is stated for each of the first 27 pairs (A179785(n), A179784(n)), n = 1..27, for which
the b-file of A179784 gives the distance; they are collected in `records`. Since y^2 = (-y)^2, y
ranges over the natural numbers, and positivity of the distance is y^2 < x^7. We checked that
A179784(n) = x^7 - isqrt(x^7)^2 at x = A179785(n) for every listed pair.
-/

namespace OMA.S_oeis_a179786

/-- The first 27 pairs (A179785(n), A179784(n)) from the OEIS b-files. -/
def records : List (ℕ × ℕ) :=
  [(2, 7),
   (3, 71),
   (6, 95),
   (8, 448),
   (10, 1756),
   (14, 2215),
   (18, 3983),
   (20, 6271),
   (28, 15231),
   (30, 26775),
   (39, 26870),
   (55, 57475),
   (59, 102703),
   (88, 221916),
   (239, 257963),
   (255, 9053750),
   (257, 9297464),
   (374, 9321703),
   (387, 27188154),
   (477, 48787589),
   (1136, 62396287),
   (1221, 83146412),
   (9104, 152244535),
   (10959, 44475611670),
   (35962, 74378479183),
   (43783, 179884971502),
   (96569, 929051699593)]

/-- Conjecture: for each listed pair (x0, d), every nonsquare x >= x0 and every y with
y^2 < x^7 satisfy d <= x^7 - y^2. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 7 → p.2 ≤ x ^ 7 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179786
