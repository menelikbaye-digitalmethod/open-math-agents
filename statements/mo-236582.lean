import Mathlib

/-!
# Total variation, Wasserstein, and Prokhorov metrics on countably infinite spaces

Source: https://mathoverflow.net/questions/236582
Credit: @harryxo

When do the three metrics give the same topology on probability measures on a
countably infinite metric space? The criterion proposed in the source discussion
is that the metric is bounded and the topology of the space is discrete.

Formalization notes
* The exponent of the Wasserstein metric is any real number `p ≥ 1`.
  We use the infimum of the expected transport cost `edist ^ p`. Taking the
  positive `p`th root gives the same convergence to zero.
* Following the questioner's clarification, a measure with infinite moment has
  distance infinity to every distinct measure and zero distance to itself.
* Total variation is the supremum of the positive differences of probabilities
  of measurable sets. Complementation gives the usual absolute-difference formula.
* We compare convergence of sequences to the same probability measure. Metric
  and extended metric topologies are first countable, so this tests equality of
  the three topologies.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OMA.S_mo_236582

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

noncomputable def totalVariation (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ s : {s : Set X // MeasurableSet s}, μ s.val - ν s.val

def IsCoupling (μ ν : Measure X) (γ : Measure (X × X)) : Prop :=
  γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

def HasMoment (p : ℝ) (μ : Measure X) : Prop :=
  ∃ x : X, (∫⁻ y, edist y x ^ p ∂μ) < ∞

noncomputable def wassersteinCost (p : ℝ) (μ ν : Measure X) : ℝ≥0∞ := by
  classical
  exact if μ = ν then 0 else
    if HasMoment p μ ∧ HasMoment p ν then
      ⨅ γ : {γ : Measure (X × X) // IsCoupling μ ν γ},
        ∫⁻ z, edist z.1 z.2 ^ p ∂γ.val
    else ∞

theorem main : ∀ (X : Type*) [MetricSpace X] [Countable X] [Infinite X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ), 1 ≤ p →
    (((∃ M : ℝ, ∀ x y : X, dist x y ≤ M) ∧ DiscreteTopology X) ↔
      ∀ (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X),
        (Tendsto (fun n => totalVariation (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) ↔
          Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0)) ∧
        (Tendsto (fun n => wassersteinCost p (μ n).toMeasure ν.toMeasure) atTop (𝓝 0) ↔
          Tendsto (fun n => levyProkhorovEDist (μ n).toMeasure ν.toMeasure) atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_236582
