import Mathlib

namespace OMA.S_arxiv_2605_26968

open MeasureTheory
noncomputable section

local instance : MeasurableSpace Real.Angle := borel _
local instance : BorelSpace Real.Angle := ⟨rfl⟩

def poisson (a : ℝ) (y : Real.Angle) : ℝ :=
  (a^2 - 1) / (a^2 + 1 - 2*a*y.cos)

def levels (μ : Measure Real.Angle) (t : ℝ) (θ : Real.Angle) : Set ℝ :=
  {d | 0 < d ∧ (∫ x, poisson (Real.exp (t*d/2)) (θ+x) ∂μ) < d}

def height (μ : Measure Real.Angle) (t : ℝ) (θ : Real.Angle) : ℝ :=
  sInf (levels μ t θ)

def physicalAngle (μ : Measure Real.Angle) (t : ℝ) (θ : Real.Angle) : Real.Angle :=
  let r := Real.exp (-t * height μ t θ / 2)
  let shift : ℝ := t * (∫ x, r * (θ+x).sin / (1 - 2*r*(θ+x).cos + r^2) ∂μ)
  Neg.neg (θ + (shift : Real.Angle))

def density (μ : Measure Real.Angle) (t : ℝ) (x : Real.Angle) : ℝ :=
  let s := t / Real.pi
  height μ s (Function.invFun (physicalAngle μ s) x) / (2*Real.pi)

theorem main :
    ∀ (μ : Measure Real.Angle) [IsProbabilityMeasure μ],
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ x : Real.Angle,
      |density μ t x - 1/(2*Real.pi)| < ε := by
  sorry

end
end OMA.S_arxiv_2605_26968
