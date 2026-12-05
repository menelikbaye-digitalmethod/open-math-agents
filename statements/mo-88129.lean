import Mathlib
/-! # When is E^x[f(X_t)] a continuous function of x?
https://mathoverflow.net/questions/88129

Two conditions answering the question: the exact weak-continuity criterion at
fixed time, and a sufficient sample-path criterion. For the latter, realize the
processes for all initial states on a common probability space, with sample
paths jointly continuous in time and initial state. Then all the expectations
in question are jointly continuous in time and initial state. This applies in
particular to Markov processes (no Markov assumption is needed for this stronger
conclusion). Continuous tests zero at the added point represent C₀(E).
-/
namespace OMA.S_mo_88129
open MeasureTheory Topology
local instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (OnePoint E) := borel _
local instance {E : Type*} [TopologicalSpace E] : BorelSpace (OnePoint E) := ⟨rfl⟩
theorem main : ∀ {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E],
    (∀ μ : E → ProbabilityMeasure (OnePoint E),
      Continuous μ ↔ ∀ f : BoundedContinuousFunction (OnePoint E) ℝ, f OnePoint.infty = 0 →
        Continuous (fun x : E => ∫ y, f y ∂(μ x : Measure (OnePoint E)))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → E → Ω → OnePoint E),
      (∀ t x, Measurable (X t x)) →
      (∀ᵐ ω ∂P, Continuous (fun p : NNReal × E => X p.1 p.2 ω)) →
      ∀ f : BoundedContinuousFunction (OnePoint E) ℝ, f OnePoint.infty = 0 →
        Continuous (fun p : NNReal × E => ∫ ω, f (X p.1 p.2 ω) ∂P)) := by sorry
end OMA.S_mo_88129
