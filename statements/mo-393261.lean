import Mathlib

namespace OMA.S_mo_393261

/-- A logarithm of a nonzero algebraic number is represented by a complex
number whose exponential is algebraic. -/
private def LogarithmsConjecture : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (w j))) →
    LinearIndependent ℚ w → AlgebraicIndependent ℚ w

/-- MathOverflow 393261. A single choice of logarithm of `a` is used for
all the powers with exponents `b`, `b²`, through `b^(d-1)`. -/
theorem main :
    LogarithmsConjecture →
      ∀ (a b w : ℂ) (d : ℕ),
        IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
        Complex.exp w = a → 2 ≤ d → (minpoly ℚ b).natDegree = d →
        AlgebraicIndependent ℚ (fun j : Fin (d - 1) => Complex.exp (b ^ (j.val + 1) * w)) := by
  sorry

end OMA.S_mo_393261
