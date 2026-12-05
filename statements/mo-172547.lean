import Mathlib

/-! Source: https://mathoverflow.net/questions/172547 -/

namespace OMA.S_mo_172547

/-- Smooth functions on the flat circle of circumference one, represented
by their periodic lifts to the real line. -/
def SmoothPeriodic (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ u ∧ Function.Periodic u 1

noncomputable def h1 (u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (u x ^ 2 + deriv u x ^ 2))

/-- The size of the gradient-pairing functional on the smooth unit ball.
The counterexample annihilates every test, so it also annihilates the
functional on the completed Sobolev space. -/
noncomputable def dualSize (u : ℝ → ℝ) : ℝ :=
  sSup {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
    a = |∫ x in (0 : ℝ)..1, deriv u x * deriv v x|}

/-- Already for r = 2 on the flat circle the proposed coercive estimate
fails, as witnessed by the smooth constant function one. -/
theorem main :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ → ℝ, SmoothPeriodic u → C * h1 u ≤ dualSize u := by sorry

end OMA.S_mo_172547
