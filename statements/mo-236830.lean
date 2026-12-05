import Mathlib

/-!
# Measurable ε-optimal selection with an analytically measurable stochastic kernel

Jefferson Huang asked whether every positive ε admits a universally measurable
feasible selector on the projection of an analytic action graph, with one-step
cost at most the section infimum plus ε.
https://mathoverflow.net/questions/236830

The first paragraph supplies the standard Borel spaces and the product action
graph. Analyticity uses Mathlib's analytic sets in a compatible Polish topology.
The paragraph introducing the cost and the kernel gives the action graph as
the domain of the cost and requires a probability measure at each point of
the graph. The kernel's lower semianalyticity is read on that same domain
for each Borel subset of the state space. Strict sublevel sets are taken in
the ambient product there, and in the ambient state space for the lower
semianalytic function `u`. The thresholds are nonnegative reals.

The formula for `η_u` integrates the nonnegative, extended-real function `u`
against the completed transition probability. This is the usual integral for
a lower semianalytic integrand, which is measurable for the completion.
The formula for `η_u^*` takes the infimum over the feasible action subtype.

The question gives the selector domain as the projection and states its cost
bound there. Its feasibility clause says all states in `X`, read here as all
states in that domain because the selector is defined only there. Universal
measurability uses the completion for each probability on the projection
with the trace σ-algebra. The positive ε is a finite real and is represented
as a positive nonnegative real.

Controls checked with exact rational arithmetic and extended-real infinity on
finite discrete spaces. With two feasible actions, the costs were 1 and 3/2
against section infimum 1. At ε = 1/2 both qualified, and at ε = 1/4 only
the first qualified. A singleton section of cost infinity qualified at both
tolerances. A state with an empty section was absent from the projection.
-/

namespace OMA.S_mo_236830

open MeasureTheory
open scoped ENNReal NNReal

def BorelAnalytic {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    (S : Set Z) : Prop :=
  @AnalyticSet Z (upgradeStandardBorel Z).toTopologicalSpace S

def LowerSemianalyticOn {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    (S : Set Z) (f : S → ℝ≥0∞) : Prop :=
  ∀ r : ℝ≥0, BorelAnalytic {z : Z | ∃ hz : z ∈ S, f ⟨z, hz⟩ < (r : ℝ≥0∞)}

def UniversallyMeasurable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (f : Z → Y) : Prop :=
  ∀ μ : Measure Z, IsProbabilityMeasure μ → NullMeasurable f μ

def ActionSection {X A : Type*} (D : Set (X × A)) (x : X) : Set A :=
  {a | (x, a) ∈ D}

def StateProjection {X A : Type*} (D : Set (X × A)) : Set X :=
  {x | ∃ a, a ∈ ActionSection D x}

noncomputable def objective {X A : Type*} [MeasurableSpace X] {D : Set (X × A)}
    (c : D → ℝ≥0∞) (p : D → Measure X) (u : X → ℝ≥0∞) (z : D) : ℝ≥0∞ :=
  c z + @lintegral (NullMeasurableSpace X (p z)) _ (p z).completion u

noncomputable def optimalValue {X A : Type*} [MeasurableSpace X] {D : Set (X × A)}
    (c : D → ℝ≥0∞) (p : D → Measure X) (u : X → ℝ≥0∞)
    (x : StateProjection D) : ℝ≥0∞ :=
  ⨅ a : ActionSection D x.val, objective c p u ⟨(x.val, a.val), a.property⟩

theorem main :
    ∀ {X A : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace A] [StandardBorelSpace A]
    (D : Set (X × A)) (hD : BorelAnalytic D)
    (c : D → ℝ≥0∞) (hc : LowerSemianalyticOn D c)
    (p : D → Measure X)
    (hp : ∀ B : Set X, MeasurableSet B → LowerSemianalyticOn D (fun z => p z B))
    (hp_prob : ∀ z : D, IsProbabilityMeasure (p z))
    (u : X → ℝ≥0∞) (hu : LowerSemianalyticOn Set.univ (fun y => u y.val))
    (ε : ℝ≥0) (_ : 0 < ε),
    ∃ φ : StateProjection D → A, UniversallyMeasurable φ ∧
      ∃ hφ : ∀ x : StateProjection D, φ x ∈ ActionSection D x.val,
        ∀ x : StateProjection D,
          objective c p u ⟨(x.val, φ x), hφ x⟩ ≤ optimalValue c p u x + (ε : ℝ≥0∞) := by
  sorry

end OMA.S_mo_236830

