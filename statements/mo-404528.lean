import Mathlib

/-!
# The cyclic group law on the uniform grid
The question represents ℤ/nℤ on the grid {0/n,...,(n-1)/n}. This gives
the exact addition rule there: add the real grid coordinates and subtract
one precisely when the integer sum crosses n.

Source: https://mathoverflow.net/questions/404528
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_404528

theorem main : ∀ n a b : ℕ, 0 < n → a < n → b < n →
    (((a+b)%n : ℕ) : ℝ) / (n : ℝ) =
      if a+b < n then (a:ℝ)/n+(b:ℝ)/n else (a:ℝ)/n+(b:ℝ)/n-1 := by sorry

end OMA.S_mo_404528