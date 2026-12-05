import Mathlib

/-!
The question asks how often the square-free part of f(k) takes each value, for an integer polynomial f.
This file states the classical decomposition that defines the square-free part: every natural number
n is b² · a with a square-free.

Source: https://mathoverflow.net/questions/159296
-/

namespace OMA.S_mo_159296

/-- Every natural number is a square times a square-free number. -/
theorem main : ∀ n : ℕ, ∃ a b : ℕ, b ^ 2 * a = n ∧ Squarefree a := by
  sorry

end OMA.S_mo_159296
