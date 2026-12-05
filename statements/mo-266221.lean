import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

/-! Matching log-normal marginal laws does not determine the law of the sum
even for a bounded continuous transform. The monitored geometric Brownian
motion uses times 1 and 4 with zero log drift and unit volatility. Its
independent log increments have variances 1 and 3.

Source: https://mathoverflow.net/questions/266221
-/

namespace OMA.S_mo_266221

open MeasureTheory ProbabilityTheory

noncomputable def sample : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 3)

noncomputable def monitored (i : Bool) (z : ℝ × ℝ) : ℝ :=
  Real.exp (if i then z.1 + z.2 else z.1)

noncomputable def coupled (i : Bool) (z : ℝ × ℝ) : ℝ :=
  Real.exp (if i then 2 * z.1 else z.1)

theorem main :
    (∀ i, sample.map (coupled i) = sample.map (monitored i)) ∧
    (∃ h : C(ℝ, ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      sample.map (fun z => h (coupled false z) + h (coupled true z)) ≠
      sample.map (fun z => h (monitored false z) + h (monitored true z))) := by sorry

end OMA.S_mo_266221
