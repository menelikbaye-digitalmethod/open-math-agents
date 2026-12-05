import Mathlib

/-!
# A283205: Numbers of the form x² + y² with x + 3y a square.

Source: https://oeis.org/A283205
Credit: @Aryan-Poonacha

The premise is part (ii) of A283170, including its restriction on w.
-/

namespace OMA.S_oeis_a283205

def IsTerm (a : ℤ) : Prop :=
  ∃ x y : ℤ, a = x^2 + y^2 ∧ IsSquare (x + 3*y)

def PartII : Prop := ∀ n : ℕ, ∃ x y z w : ℤ,
  0 ≤ w ∧ (n : ℤ) = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare (x + 3*y) ∧ IsSquare (z + 3*w)

theorem main : PartII → ∀ n : ℕ, ∃ a b : ℤ,
    IsTerm a ∧ IsTerm b ∧ (n : ℤ) = a + b := by
  sorry

end OMA.S_oeis_a283205
