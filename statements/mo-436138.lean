import Mathlib

/-!
# Detecting symmetries in polynomials that lead to nice geometric properties

Source: https://mathoverflow.net/questions/436138
Credit: @zarnab222-dev

The source calls a polynomial nice when all of its local minima are global minima and asserts, for the
two-variable example p(x,y) = (x^2-1)^2 + 4x^2y^2 + y^4: It is again easy to see from the graph that it
has exactly the same property: all local minima are also global minima.
This states that assertion: every local minimum point of p on R^2 is a global minimum point.
Conventions: p is a function on R x R; local minimum is Mathlib IsLocalMin for the product topology.
-/

namespace OMA.S_mo_436138

/-- The polynomial p(x,y) = (x^2-1)^2 + 4x^2y^2 + y^4. -/
def p (x y : ℝ) : ℝ := (x ^ 2 - 1) ^ 2 + 4 * x ^ 2 * y ^ 2 + y ^ 4

theorem main : ∀ z : ℝ × ℝ, IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) z →
    ∀ w : ℝ × ℝ, p z.1 z.2 ≤ p w.1 w.2 := by
  sorry

end OMA.S_mo_436138
