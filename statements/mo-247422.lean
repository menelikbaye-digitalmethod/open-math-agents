import Mathlib

/-!
# The Gamma function at the integers

The question asks why `Γ(x + 1)^(1/x)` looks linear for `x > 0`. Formalized here: the values it
interpolates: `Γ(n + 1) = n!` for every natural number `n`.

Source: https://mathoverflow.net/questions/247422
-/

namespace OMA.S_mo_247422

theorem main : ∀ n : ℕ, Real.Gamma (n + 1) = (n.factorial : ℝ) := by
  sorry

end OMA.S_mo_247422
