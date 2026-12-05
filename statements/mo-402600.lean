import Mathlib

/-!
# Quadratic reciprocity for the Jacobi symbol

The question asks for an efficient algorithm for a higher-order Jacobi symbol (is `a` a `2^k`-th power
mod `N`), noting that the ordinary Jacobi symbol (the case `k = 1`) is computed efficiently using
quadratic reciprocity. Formalized here: that law for the Jacobi symbol: for odd `a, b`,
`(a/b) = (-1)^((a-1)/2 · (b-1)/2) (b/a)`.

Source: https://mathoverflow.net/questions/402600
-/

namespace OMA.S_mo_402600

theorem main : ∀ a b : ℕ, Odd a → Odd b →
    jacobiSym (a : ℤ) b = (-1) ^ (a / 2 * (b / 2)) * jacobiSym (b : ℤ) a := by
  sorry

end OMA.S_mo_402600
