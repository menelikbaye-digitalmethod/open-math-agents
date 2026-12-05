import Mathlib

/-! # A305312: Discriminant of a binary quadratic Markoff form
https://oeis.org/A305312
-/
namespace OMA.S_oeis_a305312

/-- The classical discriminant of A X² + B XY + C Y². -/
def disc (A B C : ℤ) : ℤ := B^2 - 4*A*C

/-- Evaluation of the binary form with coefficients A,B,C. -/
def form (A B C X Y : ℤ) : ℤ := A*X^2 + B*X*Y + C*Y^2

/-- The result is pointwise in the largest Markoff number and so does not
require uniqueness of the triple indexed by that number.  For the integral
scaled Markoff form the auxiliary parameters satisfy m v = u² + 1. -/
theorem main : ∀ x y m : ℤ, 0 < x → x ≤ y → y ≤ m →
    x^2 + y^2 + m^2 = 3*x*y*m →
    let b := 3*m - 2
    form 1 (-(3*m)) 1 x y = -(m^2) ∧
    form 1 b (-b) (y-x) y = -(m^2) ∧
    disc 1 (-(3*m)) 1 = 9*m^2 - 4 ∧
    disc 1 b (-b) = 9*m^2 - 4 ∧
    (∀ u v : ℤ, m*v = u^2 + 1 → disc m (3*m-2*u) (v-3*u) = 9*m^2 - 4) := by sorry

end OMA.S_oeis_a305312
