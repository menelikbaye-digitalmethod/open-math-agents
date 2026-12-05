import Mathlib

namespace OMA.S_mo_149634

open MeasureTheory

/-- All probability measures on the target are common pushforwards. -/
def AllProbabilityLifts {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : I → Y → X) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ →
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ i, ν.map (p i) = μ

/-- The group maps indexed by the choice of first coordinate and by twisting.
The triple represents `(x,y,z)`. The possible second coordinates are
`y` and `x*y*z⁻¹`. -/
def fourMaps (G : Type) [Group G] (i : Bool × Bool) (p : G × G × G) : G × G :=
  (if i.1 then p.2.2 else p.1,
    if i.2 then p.1 * p.2.1 * p.2.2⁻¹ else p.2.1)

/-- Inner-regular Borel probability measures and their common lifts. -/
def AllRadonProbabilityLifts {I X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : I → Y → X) : Prop :=
  letI : MeasurableSpace X := borel X
  letI : MeasurableSpace Y := borel Y
  ∀ μ : Measure X, IsProbabilityMeasure μ → μ.InnerRegular →
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧ ∀ i, ν.map (p i) = μ

/-- A common measurable section suffices in general, and common probability
lifts require pointwise common fibers. For the four specified group maps,
every Radon probability has a common Radon lift exactly when the group
is commutative. -/
theorem main :
    (∀ (I X Y : Type) [Finite I] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSingletonClass X] (p : I → Y → X),
      (∀ i, Measurable (p i)) →
      ((∃ s : X → Y, Measurable s ∧ ∀ i x, p i (s x) = x) → AllProbabilityLifts p) ∧
      (AllProbabilityLifts p → ∀ x : X, ∃ y : Y, ∀ i, p i y = x)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [T1Space G] [IsTopologicalGroup G],
      AllRadonProbabilityLifts (fourMaps G) ↔ ∀ x y : G, x * y = y * x) := by
  sorry

end OMA.S_mo_149634
