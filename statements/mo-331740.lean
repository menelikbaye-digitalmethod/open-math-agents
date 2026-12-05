import Mathlib

/-!
# The degree-one two-variable case

For two variables and degree one in the question, F(x,y) = ax + by.
The equation F(x,y) = 1 has an integer solution exactly when the two
coefficients have greatest common divisor one.

Source: https://mathoverflow.net/questions/331740
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_331740

theorem main : ∀ a b : ℤ, (∃ x y : ℤ, a * x + b * y = 1) ↔ a.gcd b = 1 := by sorry

end OMA.S_mo_331740