import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.IsLUB

/-!
# Left- and right-continuous versions of monotone singular controls

Source: https://mathoverflow.net/questions/492023
The cited control convention is in Haussmann–Suo, §2,
https://doi.org/10.1137/S0363012993250529.

A monotone left-continuous control records the cumulative intervention before
time t. Its right limit records the cumulative intervention through t. The two
versions determine the same Stieltjes measure. Increments up to time t, starting
from the pre-action value at s, are measured on [s,t) or [s,t], respectively.
The atom at s is the value through s minus the value before s, so a fixed initial
baseline leaves room for an immediate intervention. Adding a constant to the
baseline changes neither the intervention measure nor its pathwise integrals.

Passing to left limits preserves adaptedness for any filtration. Passing to
right limits preserves adaptedness under a right-continuous filtration. A
two-outcome example shows how a control can lose adaptedness when passing to
right limits at a time that precedes the revelation of new information. The
integrator here is a nondecreasing control, so the integration is pathwise
against a locally finite Borel measure.
-/

namespace OMA.S_mo_492023

open MeasureTheory Set
open scoped ENNReal

/-- The right-continuous representative, valued after the action at time t. -/
noncomputable def through (f : ℝ → ℝ) (hf : Monotone f) : StieltjesFunction ℝ :=
  ⟨Function.rightLim f, hf.rightLim, fun t =>
    continuousWithinAt_rightLim_Ici (hf.tendsto_rightLim t)⟩

theorem main :
    (∀ (f : ℝ → ℝ) (hf : Monotone f),
      (∀ t, ContinuousWithinAt f (Iic t) t) →
      Function.leftLim (through f hf) = f ∧
      (∀ s t : ℝ, s ≤ t →
        ((through f hf).measure (Ico s t)).toReal = f t - f s ∧
        ((through f hf).measure (Icc s t)).toReal = through f hf t - f s) ∧
      (∀ s : ℝ, ((through f hf).measure {s}).toReal = through f hf s - f s)) ∧
    (∀ g : StieltjesFunction ℝ,
      (∀ t : ℝ, ContinuousWithinAt (Function.leftLim g) (Iic t) t) ∧
      through (Function.leftLim g) g.mono.leftLim = g) ∧
    (∀ (g : StieltjesFunction ℝ) (baseline : ℝ),
      (g + StieltjesFunction.const ℝ baseline).measure = g.measure) ∧
    (∀ {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m) (X : ℝ → Ω → ℝ),
      Adapted 𝓕 X → (∀ ω, Monotone fun t => X t ω) →
      Adapted 𝓕 (fun t ω => Function.leftLim (fun u => X u ω) t)) ∧
    (∀ {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m) [𝓕.IsRightContinuous]
      (X : ℝ → Ω → ℝ), Adapted 𝓕 X → (∀ ω, Monotone fun t => X t ω) →
      Adapted 𝓕 (fun t ω => Function.rightLim (fun u => X u ω) t)) ∧
    (∃ (𝓕 : Filtration ℝ (⊤ : MeasurableSpace Bool)) (X : ℝ → Bool → ℝ),
      Adapted 𝓕 X ∧ (∀ ω, Monotone fun t => X t ω) ∧
      (∀ ω t, ContinuousWithinAt (fun u => X u ω) (Iic t) t) ∧
      ¬ Adapted 𝓕 (fun t ω => Function.rightLim (fun u => X u ω) t)) := by
  sorry

end OMA.S_mo_492023
