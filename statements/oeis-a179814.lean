import Mathlib

/-!
# OEIS A179814: Values y for record minima of the positive distance d between the fifteenth power of x and the square of y

Source: https://oeis.org/A179814

Conjecture in the entry (Artur Jasinski): for any positive number x >= A179813(n), the distance d
between the fifteenth power of x and the square of any y (x not a square, y not a fifteenth power)
cannot be less than A179812(n). Here d = x^15 - y^2 > 0; the record distances are A179812, their x
values A179813 and their y values A179814.

Conventions (as in the merged statements of the same family, e.g. statements/oeis-a179812.lean):
the conjecture is stated for each of the first 20 pairs (A179813(n), A179812(n)), n = 1..20, for which
the b-file of A179812 gives the distance; they are collected in `records`. Since y^2 = (-y)^2, y
ranges over the natural numbers, and positivity of the distance is y^2 < x^15. We checked that
A179812(n) = x^15 - isqrt(x^15)^2 at x = A179813(n) for every listed pair.
-/

namespace OMA.S_oeis_a179814

/-- The first 20 pairs (A179813(n), A179812(n)) from the OEIS b-files. -/
def records : List (ℕ × ℕ) :=
  [(2, 7),
   (3, 7538),
   (5, 283261),
   (6, 494576),
   (7, 4235622),
   (8, 7135951),
   (10, 38053824),
   (11, 55905695),
   (17, 185380312),
   (18, 1208691743),
   (23, 3263221507),
   (24, 14034746735),
   (27, 14732727599),
   (35, 24211719874),
   (45, 68491624661),
   (55, 136264246246),
   (56, 5337970328375),
   (76, 6845918569200),
   (78, 15505738619231),
   (84, 30037885135088)]

/-- Conjecture: for each listed pair (x0, d), every nonsquare x >= x0 and every y with
y^2 < x^15 satisfy d <= x^15 - y^2. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 15 → p.2 ≤ x ^ 15 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179814
