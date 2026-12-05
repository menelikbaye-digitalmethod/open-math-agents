import Mathlib

/-!
# A planar Brownian motion with no state-space representation of its prescribed martingale part

Source: https://mathoverflow.net/questions/191502

Use the given planar Brownian motion on the product of its original space and
a fair coin revealed at time zero. The matrix coefficient is the identity on
one outcome and twice the identity on the other. It is adapted, constant in
time and uniformly elliptic. Its stochastic integral is exactly the selected
scalar times the planar Brownian motion. Hence a finite-variation remainder
would have to exist already on the unit time interval. The conclusion below
rules out even a deterministic map with no injectivity or continuity requirement.
The product coordinates on the plane give the same bounded-variation property
as the Euclidean norm by equivalence of the two norms.
-/

namespace OMA.S_mo_191502
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- A fair independent bit is available at time zero. -/
noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- Both scalar coefficients are strictly positive and bounded between one and two. -/
def volatility (c : Bool) : ℝ := if c then 2 else 1

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B Y : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (_hY : IsBrownianReal Y P)
    (_hI : IndepFun (fun w t => B t w) (fun w t => Y t w) P),
    ¬ ∃ f : ℝ × ℝ → ℝ × ℝ, ∀ᵐ u ∂P.prod fairCoin, BoundedVariationOn
      (fun t => f (B t u.1, Y t u.1) - volatility u.2 • (B t u.1, Y t u.1))
      (Icc 0 1) := by
  sorry

end OMA.S_mo_191502

