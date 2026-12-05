import Mathlib

/-!
# Solvability of one linear Diophantine equation in two unknowns

For the one-equation, two-unknown case of the underdetermined integer system
in the question, ax + by = n is solvable exactly when gcd(a,b) divides n.
The theorem allows arbitrary integer coefficients and nonnegative integer n.

Source: https://mathoverflow.net/questions/208147
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_208147

theorem main : ∀ a b : ℤ, ∀ n : ℕ,
    (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n := by sorry

end OMA.S_mo_208147