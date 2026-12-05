import Mathlib

/-!
# Processes with the same finite dimensional distributions as solutions to SDEs
Source: https://mathoverflow.net/questions/230128

The zero-coefficient counterexample, in a form that allows ANY unchanged driving
process W (in particular a Brownian motion). U is a positive, atomless random time
known at time zero. X has a spike at U. For sigma=b=x=0 the integral equation
is exactly X(t)=0. The finite-dimensional JOINT laws with W are unchanged,
but the simultaneous identity fails. Constant sequences already converge.
The hypotheses on U are realized by adjoining an independent uniform variable;
no property of W is needed for this stronger result.
-/
namespace OMA.S_mo_230128
open MeasureTheory
noncomputable def spike {Ω : Type*} (U : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  if U ω = t then 1 else 0

theorem main :
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ), Measurable U → (∀ᵐ ω ∂P, 0 < U ω) →
    (∀ t : ℝ, P (U ⁻¹' {t}) = 0) →
    ∀ W : ℝ → Ω → ℝ,
      Measurable (fun p : ℝ × Ω => spike U p.1 p.2) ∧
      (∀ (k : ℕ) (ts : Fin k → ℝ),
        Measure.map (fun ω i => (spike U (ts i) ω, W (ts i) ω)) P =
        Measure.map (fun ω i => ((0 : ℝ), W (ts i) ω)) P) ∧
      (∀ t : ℝ, ∀ᵐ ω ∂P, spike U t ω = 0) ∧
      (∀ᵐ ω ∂P, spike U 0 ω = 0) ∧
      (∀ t : ℝ, ∀ ω : Ω,
        Filter.Tendsto (fun _n : ℕ => (spike U t ω, W t ω)) Filter.atTop
          (nhds (spike U t ω, W t ω))) ∧
      ¬ (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → spike U t ω = 0) := by sorry
end OMA.S_mo_230128
