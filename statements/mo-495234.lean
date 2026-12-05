import Mathlib

/-!
# Comparing the homeomorphism transport distance with infinity-Wasserstein distance

Source: https://mathoverflow.net/questions/495234
Credit: @harryxo

The question asks how its homeomorphism transport distance compares to
Wasserstein distances, including the infinity-Wasserstein distance.
For that order, the Wasserstein distance is bounded above by the
homeomorphism distance, and the inequality can be strict even on the
unit circle for mutually absolutely continuous probability measures
in the same homeomorphism orbit.

Formalization notes

* A compactly supported homeomorphism fixes every point outside some compact
  set. The orbit is defined by pushing forward the reference measure.
* The homeomorphism distance uses the supremum over all points, as in the
  question. The infinity-Wasserstein distance uses the essential supremum of
  the distance under a Borel coupling with the given marginals.
* The extended nonnegative reals allow the infima and suprema on arbitrary
  metric spaces. The product metric topology supplies the Borel sigma algebra
  for couplings, including for spaces without countability assumptions.
* The strictness clause uses the unit circle with its inherited Euclidean
  distance. It includes the source's mutual absolute continuity hypothesis.
-/

namespace OMA.S_mo_495234

open MeasureTheory
open scoped ENNReal

def compactlySupported {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, h x = x

def inOrbit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ μ : Measure X) : Prop :=
  ∃ h : X ≃ₜ X, compactlySupported h ∧ γ.map h = μ

noncomputable def homeomorphismDistance {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ h : X ≃ₜ X, ⨅ (_ : compactlySupported h ∧ μ.map h = ν), ⨆ x, edist (h x) x

noncomputable def wassersteinInfinity {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ := by
  letI : MeasurableSpace (X × X) := borel (X × X)
  exact ⨅ π : Measure (X × X), ⨅ (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν),
    essSup (fun p : X × X => edist p.1 p.2) π

abbrev UnitCircle := Metric.sphere (0 : ℂ) 1

theorem main :
    (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        (γ μ ν : Measure X), IsProbabilityMeasure γ → inOrbit γ μ → inOrbit γ ν →
        wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν) ∧
    (∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν) := by
  sorry

end OMA.S_mo_495234
