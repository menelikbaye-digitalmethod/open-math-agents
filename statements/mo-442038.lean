import Mathlib

/-!
# Where does this trig. identity hold?

Source: https://mathoverflow.net/questions/442038
Credit: @marcusbuffett

A finite enumeration of all ordered exponent pairs. For length `n`, keep the
pairs with each exponent sum less than `n` and retain exactly those for which
the integer polynomial obtained by substituting `X` and `1 - X` is constant 1.
-/

namespace OMA.S_mo_442038

open scoped BigOperators

theorem main : ∀ (n : ℕ) (_ : 0 < n) (a b : Fin n → ℕ),
    (∀ θ : ℝ, ∑ i, Real.sin θ ^ (2 * a i) * Real.cos θ ^ (2 * b i) = 1) ↔
    (∀ i, a i + b i < n) ∧
      (∑ i, (Polynomial.X : Polynomial ℤ) ^ a i * (1 - Polynomial.X) ^ b i) = 1 := by sorry

end OMA.S_mo_442038
