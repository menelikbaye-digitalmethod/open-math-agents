import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An undiscounted control-affine example with an interior optimum

Source: https://mathoverflow.net/questions/295591

Take X' = u - 1/2 and Y' = -(1 - X^2) Y, with X(0)=0 and Y(0)=1.
This is a two-state specialization of the source model with zero
diffusion and controls in [0,1]. The discounted exponential in the
explicit state Y comes from its dynamics. The objective itself is
the undiscounted integral of Y.

The cost is at least one. Equality forces X to be constantly zero
for nonnegative times and the control to be 1/2 almost everywhere.
Small-amplitude trajectories have a quantitative upper bound on their
cost, which describes the limit of rapid bang–bang oscillations.
-/

namespace OMA.S_mo_295591

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable def accumulation (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, (X s)^2

noncomputable def stateY (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t+accumulation X t)

noncomputable def performance (X : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (stateY X t)

def trajectory (X u : ℝ → ℝ) : Prop :=
  Continuous X ∧ X 0 = 0 ∧
    (∀ t, 0 ≤ t → X t ∈ Icc 0 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t ∈ Icc 0 1 ∧
      HasDerivAt X (u t - 1/2) t)

def bangBang (u : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t = 0 ∨ u t = 1

noncomputable def frequency (r : ℝ) : ℝ := Real.pi/(2*r)

noncomputable def oscillatingState (r t : ℝ) : ℝ :=
  (r/Real.pi)*Real.arccos (Real.cos (frequency r*t))

noncomputable def oscillatingControl (r t : ℝ) : ℝ :=
  if 0 < Real.sin (frequency r*t) then 1 else 0

theorem main :
    (∀ X : ℝ → ℝ, Continuous X → stateY X 0 = 1 ∧
      (∀ t, 0 < stateY X t ∧
        HasDerivAt (stateY X) (-(1 - (X t)^2)*stateY X t) t) ∧
      (∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, |X s| ≤ 1) → stateY X t ≤ 1)) ∧
    (∀ X : ℝ → ℝ, Continuous X →
      (1 : ℝ≥0∞) ≤ performance X ∧
        (performance X = 1 ↔ ∀ t, 0 ≤ t → X t = 0)) ∧
    (∀ X u : ℝ → ℝ, trajectory X u →
      (performance X = 1 →
        ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t = 1/2) ∧
      (bangBang u → (1 : ℝ≥0∞) < performance X)) ∧
    (trajectory (fun _ => 0) (fun _ => 1/2) ∧ performance (fun _ => 0) = 1) ∧
    (∀ (X : ℝ → ℝ) (r : ℝ), Continuous X → 0 ≤ r → r < 1 →
      (∀ t, 0 ≤ t → |X t| ≤ r) →
      performance X ≤ ENNReal.ofReal (1/(1-r^2))) ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      trajectory (oscillatingState r) (oscillatingControl r) ∧
      bangBang (oscillatingControl r) ∧
      (1 : ℝ≥0∞) < performance (oscillatingState r) ∧
      performance (oscillatingState r) ≤ ENNReal.ofReal (1/(1-r^2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X u : ℝ → ℝ, trajectory X u ∧ bangBang u ∧
      (1 : ℝ≥0∞) < performance X ∧ performance X ≤ ENNReal.ofReal (1+ε)) := by
  sorry

end OMA.S_mo_295591
