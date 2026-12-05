import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_385910

open Polynomial Finset

/-- Question 2 asks for a sample cutoff depending only on the degree. -/
theorem main :
    ∃ f : ℕ → ℕ, ∀ (P : Polynomial ℝ) (x : ℝ),
      P.eval x * P.derivative.derivative.eval x ≤
        (1 + (P.derivative.eval x)^2 +
          ∑ i ∈ range (f P.natDegree + 1), (P.eval (i : ℝ))^2)^2 := by
  sorry

end OMA.S_mo_385910
