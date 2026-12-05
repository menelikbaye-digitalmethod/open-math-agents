import Mathlib

/-! Source: https://mathoverflow.net/questions/390035 -/

namespace OMA.S_mo_390035

open Topology MeasureTheory

/-- In global semidirect-product coordinates, the product of the two subgroup Haar measures is left Haar exactly when conjugation by the second subgroup preserves the first Haar measure. -/
theorem main : ∀ {H K G : Type*} [Group H] [Group K] [Group G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup G]
    [SecondCountableTopology H] [SecondCountableTopology K] [LocallyCompactSpace K]
    [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace G]
    [BorelSpace H] [BorelSpace K] [BorelSpace G]
    (ν : Measure H) (η : Measure K) [ν.IsHaarMeasure] [η.IsHaarMeasure]
    [SFinite ν] [SFinite η]
    (i : H →* G) (j : K →* G) (e : H × K ≃ₜ G) (φ : K → H → H),
    (∀ h k, e (h, k) = i h * j k) →
    (∀ k, Measurable (φ k)) →
    (∀ k h, j k * i h = i (φ k h) * j k) →
    ((Measure.map e (ν.prod η)).IsHaarMeasure ↔ ∀ k, MeasurePreserving (φ k) ν ν) := by sorry

end OMA.S_mo_390035
