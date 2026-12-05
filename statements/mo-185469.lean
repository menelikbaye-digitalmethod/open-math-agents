import Mathlib

/-!
# Lucas exceptions for a binary quadratic form plus a monic cubic

Source: https://mathoverflow.net/questions/185469

Credit: @max-otc

The question asks whether f(x,y,z) = 4x^2 + 3xy + 9y^2 + z^3 + 3z represents over the integers
every integer except exactly ±L_{6n+1} and ±L_{6n+5}, where L is the Lucas sequence.
Conventions: L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n (so L_1 = 1, L_2 = 3, L_3 = 4, ...),
and n ranges over all natural numbers n ≥ 0 (so L_1, L_5, L_7, L_11, ... occur).
The statement is the iff: m is represented by f iff m is not of the form ±L_{6n+1} or ±L_{6n+5}.
-/

namespace OMA.S_mo_185469

/-- Lucas numbers: `lucas 0 = 2`, `lucas 1 = 1`, `lucas (n+2) = lucas (n+1) + lucas n`. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

/-- The form `4x^2 + 3xy + 9y^2 + z^3 + 3z`. -/
def f (x y z : ℤ) : ℤ := 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 + z ^ 3 + 3 * z

theorem main : ∀ m : ℤ, (∃ x y z : ℤ, f x y z = m) ↔
    ¬ ∃ n : ℕ, m = lucas (6 * n + 1) ∨ m = -lucas (6 * n + 1) ∨
      m = lucas (6 * n + 5) ∨ m = -lucas (6 * n + 5) := by
  sorry

end OMA.S_mo_185469
