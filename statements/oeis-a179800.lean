import Mathlib

/-!
# OEIS A179800: Values y for record minima of the positive distance d between the 13th power of x and the square of y

Source: https://oeis.org/A179800

Conjecture in the entry (Artur Jasinski): for any positive number x >= A179799(n), the distance d
between the 13th power of x and the square of any y (x not a square, y not a 13th power)
cannot be less than A179798(n). Here d = x^13 - y^2 > 0; the record distances are A179798, their x
values A179799 and their y values A179800.

Conventions (as in the merged statements of the same family, e.g. statements/oeis-a179812.lean):
the conjecture is stated for each of the first 20 pairs (A179799(n), A179798(n)), n = 1..20, for which
the b-file of A179798 gives the distance; they are collected in `records`. Since y^2 = (-y)^2, y
ranges over the natural numbers, and positivity of the distance is y^2 < x^13. We checked that
A179798(n) = x^13 - isqrt(x^13)^2 at x = A179799(n) for every listed pair.
-/

namespace OMA.S_oeis_a179800

/-- The first 20 pairs (A179799(n), A179798(n)) from the OEIS b-files. -/
def records : List (ℕ × ℕ) :=
  [(2, 92),
   (3, 1679),
   (5, 39281),
   (6, 89927),
   (8, 296863),
   (11, 1530322),
   (13, 12056004),
   (14, 55972895),
   (23, 67903894),
   (24, 102383343),
   (35, 641211875),
   (40, 5148097536),
   (42, 13764973788),
   (45, 19839459725),
   (50, 87957606400),
   (54, 113794567580),
   (62, 126889914716),
   (70, 146745583311),
   (79, 880304597278),
   (85, 1154049177924)]

/-- Conjecture: for each listed pair (x0, d), every nonsquare x >= x0 and every y with
y^2 < x^13 satisfy d <= x^13 - y^2. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 13 → p.2 ≤ x ^ 13 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179800
