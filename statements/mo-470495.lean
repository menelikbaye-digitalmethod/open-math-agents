import Mathlib

/-! Source: https://mathoverflow.net/questions/470495 -/

namespace OMA.S_mo_470495

open scoped ENNReal

/-- The Dirichlet series of the number of prime factors counted with multiplicity,
expressed in terms of real zeta values on the positive integer multiples of s.
The sum is finite throughout the region s > 1. -/
theorem main :
    ∀ s : ℝ, 1 < s →
      ((∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) =
        ENNReal.ofReal (riemannZeta (s : ℂ)).re *
          ∑' k : ℕ, ENNReal.ofReal
            ((Nat.totient (k + 1) : ℝ) / (k + 1) *
              Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) ∧
      (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)) ≠ ⊤ := by sorry

end OMA.S_mo_470495
