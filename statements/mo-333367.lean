import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.S_mo_333367

-- MathOverflow 333367, quoting Erdos' L4 conjecture: for the trigonometric polynomials
-- with coefficients plus or minus 1, normalized by q^{-1/2}, the L4 norm on the unit
-- circle is bounded below by 1 + c for some positive absolute constant c.
def IsSign {q : ℕ} (ε : Fin q → ℝ) : Prop :=
  ∀ i, ε i = 1 ∨ ε i = -1

noncomputable def trig (q : ℕ) (ε : Fin q → ℝ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (q : ℝ))⁻¹ : ℂ) *
    ∑ k : Fin q, (ε k : ℂ) * Complex.exp (Complex.I * (θ * (k : ℝ)))

noncomputable def l4norm (q : ℕ) (ε : Fin q → ℝ) : ℝ :=
  ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖trig q ε θ‖ ^ 4) / (2 * Real.pi)) ^ ((1 : ℝ) / 4)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → ∀ ε : Fin q → ℝ, IsSign ε → 1 + c < l4norm q ε := by
  sorry

end OMA.S_mo_333367
