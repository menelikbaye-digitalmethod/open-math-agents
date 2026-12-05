import Mathlib
open Set

namespace OMA.S_mo_450065

/-- A deterministic first-delay-window example for the `X` equation of
MathOverflow 450065: with delay one, initial value 1/2, and driving path
`w(t)=-10t`, the classical pathwise equation holds on `[0,1]` but the value
at time one is negative. This does not assert a Brownian probability or an
asymptotic limit.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let X : ℝ → ℝ := fun t => (1/2:ℝ) - (9/4:ℝ)*t
    X 0 = 1/2 ∧ X 1 < 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      X (max (t-1) 0) = 1/2 ∧
      HasDerivAt X (X (max (t-1) 0)*(1-X (max (t-1) 0))*(-9)) t := by
  sorry

end OMA.S_mo_450065