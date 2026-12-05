import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Convergence in law of conditioned stochastic integrals

Source: Nate River, https://mathoverflow.net/questions/402690 (CC BY-SA 4.0).
The horizon is any positive time. The event in the conditioning has positive
probability, as specified in the original question. For a deterministic integrand
the Itô integral is characterized in L² by its norm and its inner products with
Brownian coordinates. These coordinates span the integrals of step functions.
The signed Stieltjes measure is specified by its increments on the time interval.
-/

namespace OMA.S_mo_402690

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

abbrev Time (T : ℝ≥0) := Set.Icc (0 : ℝ≥0) T
abbrev Path (T : ℝ≥0) := C((Time T), ℝ)

local instance (T : ℝ≥0) : MeasurableSpace (Path T) := borel (Path T)

def realTime {T : ℝ≥0} (t : (Time T)) : ℝ := (t.val : ℝ)

def start (T : ℝ≥0) : (Time T) := ⟨0, by simp⟩

/-- The isometric extension of deterministic step integration against Brownian motion. -/
def IsItoIntegral {T : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (Y : Ω → (Path T)) : Prop :=
  ∀ t : (Time T), MemLp (fun ω => Y ω t) 2 P ∧
    (∫ ω, (Y ω t) ^ 2 ∂P) = ∫ r in Ioc 0 (realTime t), (f r) ^ 2 ∧
    ∀ s : (Time T), (∫ ω, Y ω t * B s.val ω ∂P) =
      ∫ r in Ioc 0 (min (realTime s) (realTime t)), f r

/-- Pathwise integration against the signed measure of the bounded-variation path. -/
def IsStieltjesIntegral {T : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → (Path T)) (f : ℝ → ℝ) (Z : Ω → (Path T)) : Prop :=
  ∀ᵐ ω ∂P, ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    (∀ s t : (Time T), s ≤ t →
      (μ (Ioc (realTime s) (realTime t))).toReal -
        (ν (Ioc (realTime s) (realTime t))).toReal = X ω t - X ω s) ∧
    ∀ t : (Time T), Z ω t =
      (∫ r in Ioc 0 (realTime t), f r ∂μ) - ∫ r in Ioc 0 (realTime t), f r ∂ν

/-- Weak convergence in the topology of uniform convergence on paths. -/
def ConditionedConvergence {T : ℝ≥0} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B X Y Z : Ω → (Path T)) : Prop :=
  ∀ test : BoundedContinuousFunction (Path T) ℝ,
    Tendsto (fun ε : ℝ => ∫ p, test p ∂((cond P {ω | dist (B ω) (X ω) ≤ ε}).map Y))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ p, test p ∂(P.map Z)))

theorem main : ∀ (T : ℝ≥0), 0 < T →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (Bpath : Ω → Path T),
      IsBrownianReal B P → Measurable Bpath →
      (∀ᵐ ω ∂P, ∀ t : Time T, Bpath ω t = B t.val ω) →
      ∀ (f : ℝ → ℝ) (X Y Z : Ω → Path T),
        Measurable f → (∃ c : ℝ, ∀ r, |f r| ≤ c) →
        Measurable X → Measurable Y → Measurable Z → IndepFun Bpath X P →
        (∀ᵐ ω ∂P, X ω (start T) = 0 ∧ BoundedVariationOn (X ω) univ) →
        (∀ ε : ℝ, 0 < ε → 0 < P {ω | dist (Bpath ω) (X ω) ≤ ε}) →
        IsItoIntegral P B f Y → IsStieltjesIntegral P X f Z →
        ConditionedConvergence P Bpath X Y Z := by
  sorry

end OMA.S_mo_402690
