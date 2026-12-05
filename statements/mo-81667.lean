import Mathlib

/-!
# Lagrange's four-square theorem

The question discusses the classical formula for the number `r₄(n)` of representations of `n` as a sum
of four squares, and the value `r₄(100) = 744`. Formalized here: the fact that `r₄(n)` is never zero:
every natural number is a sum of four squares (Lagrange).

Source: https://mathoverflow.net/questions/81667
-/

namespace OMA.S_mo_81667

theorem main : ∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  sorry

end OMA.S_mo_81667
