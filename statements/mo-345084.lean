import Mathlib
/-! # Left invariant Haar measure of Isom(Hⁿ) and finite volume subsets
https://mathoverflow.net/questions/345084

Homogeneous-space formulation for the proper transitive unimodular isometry action. -/
namespace OMA.S_mo_345084
open MeasureTheory Set
theorem main : ∀ {X G : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X] [MulAction.IsPretransitive G X] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SigmaFinite μ] (v : Measure X) [IsLocallyFiniteMeasure v] [v.IsOpenPosMeasure] [SMulInvariantMeasure G X v] (x : X), (∀ K : Set X, IsCompact K → IsCompact ((fun g : G => g • x) ⁻¹' K)) → ∀ D : Set X, IsClosed D → v D < ⊤ → μ ((fun g : G => g • x) ⁻¹' D) < ⊤ := by sorry
end OMA.S_mo_345084
