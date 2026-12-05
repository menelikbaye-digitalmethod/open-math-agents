import Mathlib

/-!
# OEIS A179794: Values x for records of the minima of the positive distance d between the eleventh power of x and the square of y

Source: https://oeis.org/A179794

Conjecture in the entry (Artur Jasinski): for any positive number x >= A179794(n), the distance d
between the eleventh power of x and the square of any y (x not a square, y not a eleventh power)
cannot be less than A179793(n). Here d = x^11 - y^2 > 0; the record distances are A179793, their x
values A179794 and their y values A179795.

Conventions (as in the merged statements of the same family, e.g. statements/oeis-a179812.lean):
the conjecture is stated for each of the first 22 pairs (A179794(n), A179793(n)), n = 1..22, for which
the b-file of A179793 gives the distance; they are collected in `records`. Since y^2 = (-y)^2, y
ranges over the natural numbers, and positivity of the distance is y^2 < x^11. We checked that
A179793(n) = x^11 - isqrt(x^11)^2 at x = A179794(n) for every listed pair.
-/

namespace OMA.S_oeis_a179794

/-- The first 22 pairs (A179794(n), A179793(n)) from the OEIS b-files. -/
def records : List (ℕ × ℕ) :=
  [(2, 23),
   (3, 747),
   (6, 8847),
   (7, 12654),
   (8, 166831),
   (10, 484471),
   (14, 573055),
   (18, 1248668),
   (20, 1602775),
   (26, 8764352),
   (28, 72820023),
   (32, 94338007),
   (38, 143404871),
   (52, 155195023),
   (60, 262310000),
   (77, 1529935249),
   (145, 4884962400),
   (168, 19571071932),
   (222, 146228748359),
   (237, 318603821009),
   (268, 635586109888),
   (279, 1305633968055)]

/-- Conjecture: for each listed pair (x0, d), every nonsquare x >= x0 and every y with
y^2 < x^11 satisfy d <= x^11 - y^2. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 11 → p.2 ≤ x ^ 11 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179794
